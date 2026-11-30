-- Prove2me | Theorems.hex_66.hex_be.Thm_Formalism_MainNotions_N_Ln34_MQ_tf_of
-- name    : Formalism.MainNotions.N.Ln34.MQ.tf_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:30:16.376061+00:00
-- url     : https://prove2.me/theorems/66be478f-31f6-5989-bf3d-e2f98ac28c32
-- title:
--   MQ: tf of
-- statement:
--   The MQ construction uses the tf of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelQPfA.lean#L175-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelQPfA.lean#L175-L212

import Definitions.hex_3d.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpansionFormAll
import Definitions.hex_1e.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.MQ
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
variable {W T}

theorem Formalism.MainNotions.N.Ln34.MQ.tf_of (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop) (π' Eπ : LetA O n) (h' : ℕ) (c : ZMod n)
    (hπu : IsUnit (algebraMap (LetA O n) W.EE π'))
    (h1 : NL W T Pt π' Eπ h' c ≤ LamLA W T π' Eπ h' c ⊤)
    (h5 : ∀ x ∈ LamLA W T π' Eπ h' c ⊤, ∀ k : ℕ, ((PD.p : ℕ) : O) ^ k • x ∈ NL W T Pt π' Eπ h' c →
      x ∈ NL W T Pt π' Eπ h' c)
    (hsat : ∀ a : O, a ≠ 0 → ∀ z : LA W T π' c, smulLA W T π' c π' z ∈ LinearMap.range (toLA W T π' c ⊤) →
      a • z ∈ LinearMap.range (toLA W T π' c ⊤) → z ∈ LinearMap.range (toLA W T π' c ⊤))
    (hℓ : ∀ a : O, a ≠ 0 → ∃ (k : ℕ) (b : O), ((PD.p : ℕ) : O) ^ k = b * a) :
    ∀ (a : O) (q : QL W T Pt π' Eπ h' c), a ≠ 0 → a • q = 0 → q = 0 := by sorry

-- Prove2me | Theorems.hex_b4.hex_1f.Thm_Formalism_MainNotions_N_Ln34_framepf_JLA_sat
-- name    : Formalism.MainNotions.N.Ln34.framepf_JLA_sat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:31:01.450181+00:00
-- url     : https://prove2.me/theorems/b41f3c80-26e9-4c2f-a2d1-f1b09e050bb2
-- title:
--   Ln34: framepf JLA sat
-- statement:
--   The Ln34 construction uses the framepf JLA sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfNat.lean#L185-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfNat.lean#L185-L251

import Definitions.hex_8b.hex_4f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPhi
import Definitions.hex_ab.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_InvLiftPfA
import Definitions.hex_eb.hex_95.Def_Formalism_SharpRestriction_LevelLetterCocycles_ClassMapStep
import Definitions.hex_92.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfNat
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n}
variable {T : LocLat G Qp LL O} (π' : LetA O n) (c : ZMod n)

theorem Formalism.MainNotions.N.Ln34.framepf_JLA_sat {r : ℕ} (eL : LcQ W T π' c ≃ₗ[O] (Fin r → O)) (Eπ : LetA O n) (h' M : ℕ)
    (hu : IsUnit (algebraMap (LetA O n) W.EE π')) (huE : IsUnit (algebraMap (LetA O n) W.EE Eπ))
    (hℓ : ∀ o : O, ((PD.p : ℕ) : O) * o = 0 → o = 0) (j : ℕ) (x : LA W T π' c)
    (hx : x ∈ LamLA W T π' Eπ h' c ⊤) (hj : ((PD.p : ℕ) : O) ^ j • x ∈ JLA W T π' Eπ h' M c) :
    x ∈ JLA W T π' Eπ h' M c := by sorry

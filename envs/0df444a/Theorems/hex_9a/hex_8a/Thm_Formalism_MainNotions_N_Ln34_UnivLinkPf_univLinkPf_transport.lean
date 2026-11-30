-- Prove2me | Theorems.hex_9a.hex_8a.Thm_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_transport
-- name    : Formalism.MainNotions.N.Ln34.UnivLinkPf.univLinkPf_transport
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:58:13.857587+00:00
-- url     : https://prove2.me/theorems/9a8ab26a-a127-5e7a-be35-af08b85793e6
-- title:
--   Univ Link Pf: univ Link Pf transport
-- statement:
--   The Univ Link Pf construction uses the univ Link Pf transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UnivLinkPfA.lean#L181-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UnivLinkPfA.lean#L181-L203

import Definitions.hex_c6.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionFree
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_0e.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UnivLinkPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UnivLinkPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable (T : LocLat G Qp LL O)

theorem Formalism.MainNotions.N.Ln34.UnivLinkPf.univLinkPf_transport {Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop} {π' Eπ : LetA O n} {h' M : ℕ}
    {c : ZMod n} {α : FrA W π' Eπ h' M c} {β : FrB W π' Eπ h' M c}
    (hMF : ModelF W T Pt π' Eπ h' M c α β) (hM : 1 ≤ M) {k r : ℕ}
    (X : ↥(LamLA W T π' Eπ h' c ⊤)) (Y : ↥(LamPS W T Eπ h' c))
    (hX : α T X = Submodule.Quotient.mk Y)
    (Xj : Fin k → ↥(LamLA W T π' Eπ h' c ⊤)) (Yj : Fin k → ↥(LamPS W T Eπ h' c))
    (hXj : ∀ j, α T (Xj j) = Submodule.Quotient.mk (Yj j))
    (Xb : Fin r → ↥(LamLA W T π' Eπ h' c ⊤)) (Yb : Fin r → ↥(LamPS W T Eπ h' c))
    (hXb : ∀ i, α T (Xb i) = Submodule.Quotient.mk (Yb i)) (o : Fin r → O)
    (hrel : (X : LA W T π' c) - ∑ j, (Xj j : LA W T π' c) - ∑ i, o i • (Xb i : LA W T π' c) ∈
      piNL W T Pt π' Eπ h' c 1) :
    (Y : W.DD T) - ∑ j, (Yj j : W.DD T) - ∑ i, o i • (Yb i : W.DD T) ∈ PiNS W T π' 1 := by sorry

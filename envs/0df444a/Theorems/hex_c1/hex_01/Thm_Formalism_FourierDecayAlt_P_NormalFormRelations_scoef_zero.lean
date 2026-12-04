-- Prove2me | Theorems.hex_c1.hex_01.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_scoef_zero
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.scoef_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:20:45.055495+00:00
-- url     : https://prove2.me/theorems/c10170b3-a7e4-5b7f-b9f7-b72a9e007669
-- title:
--   Normal Form Relations: scoef zero
-- statement:
--   The Normal Form Relations construction uses the scoef zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/EvQTrJBFF.lean#L114-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/EvQTrJBFF.lean#L114-L159

import Definitions.hex_71.hex_80.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_StepCpt
import Definitions.hex_5d.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_ModelLoc
import Definitions.hex_8e.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibMain
import Definitions.hex_ad.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomEmpty
import Definitions.hex_51.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocOpAdj
import Definitions.hex_51.hex_0a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CellSmoothness
import Definitions.hex_69.hex_34.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_EvQTrJBFF
import Theorems.hex_af.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_qq
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_8c.hex_ad.Thm_Formalism_FourierDecayAlt_P_WordLiftInduction_word

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.MainStatements.NFTie
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.scoef_zero (p : KB.Pl P Wp Wq) {w : List C.Letter} {a : Wd.Ix (Fin w.length)} {Q o : ℕ}
    {L : Fin (Q + 1) → B.DiffOp P.k P.r Wp Wq} (hS : IsSCoef p w a Q L) {Dop : B.DiffOp P.k P.r Wp Wq}
    (ho : ∀ T ∈ Dop, T.word.length ≤ o)
    (hΘ : ∀ F, ∀ g ∈ C6.domL p.T.base ∅, p.Θ.Θ w a F g = B.opApply Dop F g)
    {F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)} (hF : B.CkOn ⊤ (B.GV P.k P.r) F) {g : B.Mat P.k P.r}
    (hg : g ∈ C6.domL p.T.base ∅) (qq : Fin (Q + 1)) (hq : o < qq) : B.opApply (L qq) F g = 0 := by sorry

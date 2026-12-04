-- Prove2me | Theorems.hex_97.hex_81.Thm_CompanionTheory_NFCpt_ew_low
-- name    : CompanionTheory.NFCpt.ew_low
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:32:06.797105+00:00
-- url     : https://prove2.me/theorems/9781602d-236a-5358-aac2-1fd9ad07e2a3
-- title:
--   NFCpt: ew low
-- statement:
--   The NFCpt construction uses the ew low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/DiscreteGroupWaves/NFTopCpt.lean#L105-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/DiscreteGroupWaves/NFTopCpt.lean#L105-L112

import Definitions.hex_64.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramLocSetCApp
import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Definitions.hex_66.hex_d9.Def_CompanionTheory_AutomorphicTheory_DiscreteGroupWaves_NFTopSq
import Definitions.hex_e8.hex_60.Def_CompanionTheory_AutomorphicTheory_DiscreteGroupWaves_NFTopCpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.NFCpt
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Filter Topology MeasureTheory
noncomputable section
open Classical
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem CompanionTheory.NFCpt.ew_low (p : KB.Pl P Wp Wq) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (w : List C.Letter) {j : ℕ} (hj : j ≤ P.r)
    {h : C.LPt} (hh : D.IsLocPt h j) :
    TBB.Ew p (fun _ => 1) F j w h = C.nAux P.k P.r 0 (fun _ _ => 1) 1 h * (p.RR F j w h h).re := by sorry

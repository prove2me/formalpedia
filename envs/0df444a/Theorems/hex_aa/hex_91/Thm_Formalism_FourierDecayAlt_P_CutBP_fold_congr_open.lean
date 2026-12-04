-- Prove2me | Theorems.hex_aa.hex_91.Thm_Formalism_FourierDecayAlt_P_CutBP_fold_congr_open
-- name    : Formalism.FourierDecayAlt.P.CutBP.fold_congr_open
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:07:19.343422+00:00
-- url     : https://prove2.me/theorems/aa91129d-9a7a-5921-a4bf-6bc6b502248c
-- title:
--   Cut BP: fold congr open
-- statement:
--   The Cut BP construction uses the fold congr open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/cut_PtwCut.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/cut_PtwCut.lean#L42-L52

import Definitions.hex_73.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimEvT
import Definitions.hex_03.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLemB
import Definitions.hex_04.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnCVLocal
import Definitions.hex_31.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCV
import Definitions.hex_67.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_PtwCut
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Matrix MeasureTheory Filter Topology Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.fold_congr_open (s : ℂ) {U : Set (B.Mat k r)} (hU : IsOpen U) {X Y : B.Mat k r → (Wq →L[ℂ] Wp)}
    (hX : B.CkOn ⊤ (B.GV k r) X) (hY : B.CkOn ⊤ (B.GV k r) Y) (he : ∀ x ∈ U ∩ B.GV k r, X x = Y x) :
    ∀ (w : List C.Letter), ∀ x ∈ U ∩ B.GV k r,
      w.foldr (fun a G => s • Q.CV k r (a.2 : ℂ) G) X x = w.foldr (fun a G => s • Q.CV k r (a.2 : ℂ) G) Y x
  := by sorry

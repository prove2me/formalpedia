-- Prove2me | Theorems.hex_8f.hex_dc.Thm_Formalism_FourierDecayAlt_P_PBG_rdV_kr
-- name    : Formalism.FourierDecayAlt.P.PBG.rdV_kr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T06:49:37.344872+00:00
-- url     : https://prove2.me/theorems/8fdcd53d-0d55-5040-80e7-91714d6813ab
-- title:
--   PBG: rd V kr
-- statement:
--   The PBG construction uses the rd V kr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SigmaFiniteOfHaar.lean#L121-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SigmaFiniteOfHaar.lean#L121-L132

import Definitions.hex_d8.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Imports
import Definitions.hex_cf.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RightSingleRule_PatEntryZero
import Definitions.hex_93.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermVectorIdentity
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
open Formalism.FourierDecayAlt.Q.QRR

theorem Formalism.FourierDecayAlt.P.PBG.rdV_kr (Bs : B.RealPlaceData k r Wp Wq) (F : B.Mat k r → (Wq →L[ℂ] Wp)) (x : B.Mat k r) (l : Fin r)
    (X : B.Mat k r) (hX : Pat k r l X) (hS : dag k r X = -X) :
    RdV X (Kr Bs F) x = (ell k r Bs.z' X - star (ell k r Bs.z' X)) • Kr Bs F x := by sorry

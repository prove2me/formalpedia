-- Prove2me | Theorems.hex_77.hex_58.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_conj_smooth__47f91c1c60d7
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_conj_smooth__47f91c1c60d7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:29:02.489873+00:00
-- url     : https://prove2.me/theorems/775824f5-c138-5fa6-8012-d8ae209e3b78
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab conj smooth  47f91c1c60d7: P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab conj smooth  47f91c1c60d7
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab conj smooth  47f91c1c60d7 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab conj smooth  47f91c1c60d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadDZKapLeft.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadDZKapLeft.lean#L69-L70

import Definitions.hex_a3.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadDZCompLeft
import Definitions.hex_9d.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeA
import Definitions.hex_90.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCRadSpSmooth
import Definitions.hex_22.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferFn
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_dc.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadDZKapLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.LNab
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_conj_smooth__47f91c1c60d7 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun ζ : ℂ => starRingEnd ℂ ζ) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«Gauge».«GC».«LNab».«conj_smooth'» := P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_conj_smooth__47f91c1c60d7

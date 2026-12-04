-- Prove2me | Theorems.hex_61.hex_bd.Thm_Formalism_FourierDecayAlt_P_GTRRSecH_secB_rot
-- name    : Formalism.FourierDecayAlt.P.GTRRSecH.secB_rot
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:19:25.073341+00:00
-- url     : https://prove2.me/theorems/61bd91a2-2cfd-5769-97f8-047e53e3df8f
-- title:
--   GTRRSec H: sec B rot
-- statement:
--   The GTRRSec H construction uses the sec B rot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRSec.lean#L171-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRSec.lean#L171-L196

import Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
import Definitions.hex_69.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GTRRSecH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.SettingConstruction Formalism.FourierDecayAlt.P.TwoByOneBlock Formalism.FourierDecayAlt.P.TheSec
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.GTRRSecH.secB_rot (hk : 1 ≤ k) {a b : Fin (k + 1) → ℂ} {T T' : ℝ}
    (hA : gA k a T ∈ UH (Hb k)) (hB : gB k b T' ∈ UH (Hb k)) (ζ : ℂ) (φ : ℝ) :
    theSecB k a b T T' ζ * (Complex.exp ((φ : ℂ) * Complex.I) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)) =
      (gA k a T * dOne k φ * (gA k a T)⁻¹) * theSecB k a b T T' (ζ * Complex.exp ((φ : ℂ) * Complex.I)) *
        ((gB k b T')⁻¹ * dTwo k φ * gB k b T') := by sorry

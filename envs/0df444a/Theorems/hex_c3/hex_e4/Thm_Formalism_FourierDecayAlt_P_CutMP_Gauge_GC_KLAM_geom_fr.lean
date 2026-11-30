-- Prove2me | Theorems.hex_c3.hex_e4.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLAM_geom_fr
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM.geom_fr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:33:57.396345+00:00
-- url     : https://prove2.me/theorems/c3e4694f-b96f-5d22-bd5a-d3b7f99b4d23
-- title:
--   KLAM: geom fr
-- statement:
--   The KLAM construction uses the geom fr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreKLAtMost.lean#L129-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreKLAtMost.lean#L129-L186

import Definitions.hex_64.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTKLineCut
import Definitions.hex_ea.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProductIntervalFrames
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_db.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieBracketMultiplication
import Definitions.hex_32.hex_b1.Def_Lemmata_GeneralBFactSecondAltForm_Imports
import Definitions.hex_77.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLAtMost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM
open Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx8
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM.geom_fr {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z')
    (hT : 0 < Tz k r z) (hT' : 0 < Tz k r z') {g : Q.Mx k r} (hg : g ∈ Q.Glev k r (Fin.last r))
    (hne : Q.GGl k r z z' g ≠ 0) {m : ℕ} {Fr : Fin m → Fin (2 * r + k + 1) → ℂ}
    (hFr : Q.IsFrameOf k r [g⁻¹ *ᵥ z, z'] Fr) :
    ∃ (e' f : Fin (2 * r + k + 1) → ℂ) (s c s₂ c₂ : ℂ), s ≠ 0 ∧ s₂ ≠ 0 ∧
      e' = s • (g⁻¹ *ᵥ z + c • z') ∧ f = s₂ • (z' + c₂ • (g⁻¹ *ᵥ z)) ∧
      (inWb k r e' ∧ herm (Hpk k r) e' z' = 0 ∧ herm (Hpk k r) e' e' = 1) ∧
      (inWb k r (g *ᵥ f) ∧ herm (Hpk k r) (g *ᵥ f) z = 0 ∧ herm (Hpk k r) (g *ᵥ f) (g *ᵥ f) = 1) ∧
      Q.IsFrameOf k r [z', e'] Fr ∧ Q.IsFrameOf k r [z, g *ᵥ f] (fun a => g *ᵥ Fr a) := by sorry

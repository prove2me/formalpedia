-- Prove2me | Theorems.hex_89.hex_0e.Thm_Formalism_L2_SG_Pf_BH_scale_lim
-- name    : Formalism.L2.SG.Pf.BH.scale_lim
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:33:23.507819+00:00
-- url     : https://prove2.me/theorems/890e1822-089a-5736-b9bc-d33e9ef0af52
-- title:
--   BH: scale lim
-- statement:
--   The BH construction uses the scale lim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHRA.lean#L60-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHRA.lean#L60-L77

import Mathlib
import Definitions.hex_8b.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHR
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_bc.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHRA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf

theorem Formalism.L2.SG.Pf.BH.scale_lim (hV : VolLim) (k r : ℕ) (μb : Measure (Mt k r))
    (hμb : IsGaugeOn (Formalism.FourierDecayAlt.B2.UWb k r) μb) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ρ : ℝ => (Vol k r μb (a * ρ)).toReal / gVol k r ρ) (𝓝[>] 0)
      (𝓝 (((2 : ℝ) ^ r)⁻¹ * a ^ dG k r)) := by sorry

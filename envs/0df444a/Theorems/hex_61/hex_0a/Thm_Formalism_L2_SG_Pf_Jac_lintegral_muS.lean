-- Prove2me | Theorems.hex_61.hex_0a.Thm_Formalism_L2_SG_Pf_Jac_lintegral_muS
-- name    : Formalism.L2.SG.Pf.Jac.lintegral_muS
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:17:31.038402+00:00
-- url     : https://prove2.me/theorems/610a691a-c2b3-5e3a-87bd-04cddb71ee33
-- title:
--   Jac: lintegral mu S
-- statement:
--   The Jac construction uses the lintegral mu S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstPf.lean#L121-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstPf.lean#L121-L126

import Mathlib
import Definitions.hex_3c.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConst
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_b9.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Jac
open Formalism.QuantumDeterminants
variable {k r : ℕ}

theorem Formalism.L2.SG.Pf.Jac.lintegral_muS (μW μN : Measure (Mt k r)) [SFinite μW] [SFinite μN] {f : Mt k r → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s ∂(Formalism.MainNotions.S.muS μW μN) = ∫⁻ h, ∫⁻ n, f (mm h n) ∂μN ∂μW := by sorry

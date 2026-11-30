-- Prove2me | Theorems.hex_c9.hex_8a.Thm_GlobalTheory_SgInf_OrbNorm_continuous_opn
-- name    : GlobalTheory.SgInf.OrbNorm.continuous_opn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:48:58.194136+00:00
-- url     : https://prove2.me/theorems/c98a703e-f95d-5ea8-b99f-23d42ffcf439
-- title:
--   Orb Norm: continuous opn
-- statement:
--   The Orb Norm construction uses the continuous opn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselOrbitOpNormIntegralFiniteOnCompactRegular.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselOrbitOpNormIntegralFiniteOnCompactRegular.lean#L12-L17

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_8c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRegularDoubleCosetPolynomialPropernessStatement
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_32.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroupStatement
import Definitions.hex_bd.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOrbitOpNormIntegralFiniteOnCompactRegular
import Theorems.hex_ff.hex_34.Thm_GlobalTheory_SgGrowth_continuous_opn
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_SgInf_FrameBound_continuous_opn
import Theorems.hex_97.hex_56.Thm_GlobalTheory_SgInf_OpNormU_continuous_opn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.OrbNorm

theorem GlobalTheory.SgInf.OrbNorm.continuous_opn {n : ℕ} : Continuous (opn : Matrix (Fin n) (Fin n) ℂ → ℝ) := by sorry

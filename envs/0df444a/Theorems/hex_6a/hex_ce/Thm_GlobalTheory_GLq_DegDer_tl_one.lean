-- Prove2me | Theorems.hex_6a.hex_ce.Thm_GlobalTheory_GLq_DegDer_tl_one
-- name    : GlobalTheory.GLq.DegDer.tl_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:39:02.542418+00:00
-- url     : https://prove2.me/theorems/6ace2e2a-9049-5799-859b-843b7c75ede6
-- title:
--   Deg Der: tl one
-- statement:
--   The Deg Der construction uses the tl one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ClassFunctionDegreeEqSumDerivatives.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ClassFunctionDegreeEqSumDerivatives.lean#L16-L20

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_87.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicClassFunBlockDiagonalEqSumDerivatives
import Definitions.hex_b5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GgOneAndIsClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_26.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassFunctionDegreeEqSumDerivatives
import Theorems.hex_de.hex_7d.Thm_GlobalTheory_GLm_Stages_tl_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.DegDer
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.DegDer.tl_one {a n : ℕ} (h : a ≤ n) : tl a (1 : Mt g n) = (1 : Mt g a) := by sorry

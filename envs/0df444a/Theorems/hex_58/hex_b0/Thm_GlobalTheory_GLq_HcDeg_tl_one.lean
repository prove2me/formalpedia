-- Prove2me | Theorems.hex_58.hex_b0.Thm_GlobalTheory_GLq_HcDeg_tl_one
-- name    : GlobalTheory.GLq.HcDeg.tl_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:02:06.604067+00:00
-- url     : https://prove2.me/theorems/58b07877-3bf7-4065-9397-d55fb1b8238c
-- title:
--   Hc Deg: tl one
-- statement:
--   The Hc Deg construction uses the tl one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraProductListDegree.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraProductListDegree.lean#L44-L47

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_70.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.HcDeg
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.HcDeg.tl_one (a b : ℕ) : tl a (1 : Mt g (a + b)) = 1 := by sorry

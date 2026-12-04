-- Prove2me | Theorems.hex_54.hex_25.Thm_GlobalTheory_PrismS_Poly_mem_OL_of_norm_le
-- name    : GlobalTheory.PrismS.Poly.mem_OL_of_norm_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:54:00.982319+00:00
-- url     : https://prove2.me/theorems/5425c383-41d9-5137-836d-b5959b8be3d0
-- title:
--   Poly: mem OL of norm le
-- statement:
--   The Poly construction uses the mem OL of norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicIntegersEqWittZetaSubOne.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicIntegersEqWittZetaSubOne.lean#L13-L22

import Mathlib
import Definitions.hex_88.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbWInjective
import Definitions.hex_0a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPrimitiveRootPrimePowSubOnePadicComplex
import Definitions.hex_bf.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEqZpowOfMemMaxUnramifiedSubfield
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_88.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicIntegersEqWittZetaSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Prism GlobalTheory.PrismS Polynomial
open scoped IntermediateField
open GlobalTheory GlobalTheory.PrismS GlobalTheory.PrismS.Poly
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.PrismS.Poly.mem_OL_of_norm_le (K : FinExt l) (y : ↥K.1) (h : ‖(y : Om l)‖ ≤ 1) : y ∈ OL K := by sorry

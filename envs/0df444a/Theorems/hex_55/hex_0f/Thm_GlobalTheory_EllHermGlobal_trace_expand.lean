-- Prove2me | Theorems.hex_55.hex_0f.Thm_GlobalTheory_EllHermGlobal_trace_expand
-- name    : GlobalTheory.EllHermGlobal.trace_expand
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:34:38.960614+00:00
-- url     : https://prove2.me/theorems/550f45d6-2ac9-5de1-a94f-9675b2a28861
-- title:
--   Ell Herm Global: trace expand
-- statement:
--   The Ell Herm Global construction uses the trace expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHermitianFormCharPoly.lean#L136-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHermitianFormCharPoly.lean#L136-L146

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_2e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticCharpolySelfReciprocal
import Definitions.hex_ab.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfTraceMulOfSeparableGenerated
import Definitions.hex_04.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianFormCharPoly
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.EllHermGlobal
variable {E : Type} [Field E]

theorem GlobalTheory.EllHermGlobal.trace_expand {A : Type} [CommRing A] [Algebra E A] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι E A) (c : E →+* E) (σ : A →+* A)
    (hσ : ∀ e, σ (algebraMap E A e) = algebraMap E A (c e)) (x y : A) :
    Algebra.trace E A (σ x * y) = ∑ k, ∑ l, c (b.repr x k) * Algebra.trace E A (σ (b k) * b l) * b.repr y l := by sorry

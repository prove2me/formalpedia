-- Prove2me | Theorems.hex_bd.hex_18.Thm_GlobalTheory_heightOne_eq_span_irreducible
-- name    : GlobalTheory.heightOne_eq_span_irreducible
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:07:34.367135+00:00
-- url     : https://prove2.me/theorems/bd18ac69-4b47-5ea7-8400-cb59c533bd76
-- title:
--   Global Theory: height One eq span irreducible
-- statement:
--   The Global Theory construction uses the height One eq span irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemTraceDualLocalizationIffForallRegularForm.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemTraceDualLocalizationIffForallRegularForm.lean#L11-L23

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_8d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularTopFormPoleOrderHeightOnePrimeStatement
import Definitions.hex_d7.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureHeightEqOneOfLiesOverStatement
import Definitions.hex_4f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureHeightOneUniformizerRamificationAStatement
import Definitions.hex_8a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemLocalizationIffForallPrimeStatement
import Definitions.hex_fb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTraceDualLocalizationIffForallRegularForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory

theorem GlobalTheory.heightOne_eq_span_irreducible : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (d : ℕ) (u : Fin d → F), AlgebraicIndependent k u → ∀ (A : Subalgebra k F), A = Algebra.adjoin k (Set.range u) → ∀ (p : Ideal A), p.IsPrime → p.height = 1 → ∃ t : A, Irreducible t ∧ p = Ideal.span {t} := by sorry

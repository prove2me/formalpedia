-- Prove2me | Theorems.hex_79.hex_d6.Thm_GlobalTheory_GLq_TrIdem_zOf_coeff
-- name    : GlobalTheory.GLq.TrIdem.zOf_coeff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:11:41.250849+00:00
-- url     : https://prove2.me/theorems/79d60d7a-a3ee-413e-9538-2b6694a458cc
-- title:
--   Tr Idem: z Of coeff
-- statement:
--   The Tr Idem construction uses the z Of coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GroupAlgebraTraceIdempotentAndIrreducibleDegree.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GroupAlgebraTraceIdempotentAndIrreducibleDegree.lean#L9-L12

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_84.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraTraceIdempotentAndIrreducibleDegree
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
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.TrIdem

theorem GlobalTheory.GLq.TrIdem.zOf_coeff {G : Type} [Group G] [Fintype G] (χ : G → ℂ) (y : G) :
    (zOf χ).coeff y = χ 1 / (Fintype.card G : ℂ) * χ y⁻¹ := by sorry

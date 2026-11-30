-- Prove2me | Theorems.hex_56.hex_41.Thm_GlobalTheory_BK_Cycle_order_eq_zero_of_ne
-- name    : GlobalTheory.BK.Cycle.order_eq_zero_of_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:53:31.08807+00:00
-- url     : https://prove2.me/theorems/5641b3c8-ca77-44ea-92fa-e273990a5c58
-- title:
--   Cycle: order eq zero of ne
-- statement:
--   The Cycle construction uses the order eq zero of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormConstantCoeffEqOneOfEisensteinFrobeniusCycle.lean#L291-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormConstantCoeffEqOneOfEisensteinFrobeniusCycle.lean#L291-L294

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
import Definitions.hex_6b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormConstantCoeffEqOneOfEisensteinFrobeniusCycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.Cycle
open PowerSeries GlobalTheory.BK
variable {K : Type} [NormedField K] [IsUltrametricDist K]
omit [IsUltrametricDist K]

theorem GlobalTheory.BK.Cycle.order_eq_zero_of_ne {f : K⟦X⟧} (h : constantCoeff f ≠ 0) : f.order = (0 : ℕ) := by sorry

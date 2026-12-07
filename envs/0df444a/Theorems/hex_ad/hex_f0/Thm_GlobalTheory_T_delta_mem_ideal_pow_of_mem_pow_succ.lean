-- Prove2me | Theorems.hex_ad.hex_f0.Thm_GlobalTheory_T_delta_mem_ideal_pow_of_mem_pow_succ
-- name    : GlobalTheory.T.delta_mem_ideal_pow_of_mem_pow_succ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:14:13.855573+00:00
-- url     : https://prove2.me/theorems/adf066c3-76da-5c18-945a-e2fb9af032d5
-- title:
--   T: delta mem ideal pow of mem pow succ
-- statement:
--   The T construction uses the delta mem ideal pow of mem pow succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeltaMemIdealPowOfMemPowSuccStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeltaMemIdealPowOfMemPowSuccStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e0.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaMemIdealPowOfMemPowSucc
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaMemIdealPowOfMemPowSuccStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.delta_mem_ideal_pow_of_mem_pow_succ : ∀ (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] (D : Delta l A) (J : Ideal A), (l : A) ∈ J → ∀ (n : ℕ), ∀ x ∈ J ^ (n + 1), D.δ x ∈ J ^ n := by sorry

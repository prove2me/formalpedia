-- Prove2me | Theorems.hex_9a.hex_4a.Thm_GlobalTheory_add_mul_inj_of_lt
-- name    : GlobalTheory.add_mul_inj_of_lt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:17:56.116752+00:00
-- url     : https://prove2.me/theorems/9a4a0209-e065-5f5f-8196-a4b5f2d7b52d
-- title:
--   Global Theory: add mul inj of lt
-- statement:
--   The Global Theory construction uses the add mul inj of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LagrangePrimePowMemIsotypicDegreePolySpan.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LagrangePrimePowMemIsotypicDegreePolySpan.lean#L23-L30

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationBounds
import Definitions.hex_1e.hex_f6.Def_Formalism_PadicSubsetSums_StableGradedCounts_ARCReuse
import Definitions.hex_9c.hex_6a.Def_Formalism_PadicSubsetSums_StableGradedCounts_LagrangeBound
import Definitions.hex_48.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LagrangePrimePowMemIsotypicDegreePolySpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory

theorem GlobalTheory.add_mul_inj_of_lt {e x y n m : ℕ} (hx : x < e) (hy : y < e) (h : x + n * e = y + m * e) :
    x = y ∧ n = m := by sorry

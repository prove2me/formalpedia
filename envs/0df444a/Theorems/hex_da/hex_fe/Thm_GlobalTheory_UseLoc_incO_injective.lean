-- Prove2me | Theorems.hex_da.hex_fe.Thm_GlobalTheory_UseLoc_incO_injective
-- name    : GlobalTheory.UseLoc.incO_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:20:40.478561+00:00
-- url     : https://prove2.me/theorems/dafe55df-45d9-516f-8814-c39e2b9198c3
-- title:
--   Use Loc: inc O injective
-- statement:
--   The Use Loc construction uses the inc O injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIntegralRetractionLocalIntegers.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIntegralRetractionLocalIntegers.lean#L54-L58

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_95.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralRetractionLocalIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N Formalism.BasicNotions.Loc GlobalTheory.UseLoc
open GlobalTheory GlobalTheory.UseLoc

theorem GlobalTheory.UseLoc.incO_injective {l : ℕ} [Fact l.Prime] {LL LL' : FinExt l} (h : LL.1 ≤ LL'.1) :
    Function.Injective (incO h) := by sorry

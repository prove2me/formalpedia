-- Prove2me | Theorems.hex_81.hex_51.Thm_P2M_LateralTheory_DivDb_DegPoly__not_li_iff_0f657891fb24
-- name    : P2M_LateralTheory_DivDb_DegPoly__not_li_iff_0f657891fb24
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:50:07.730366+00:00
-- url     : https://prove2.me/theorems/81518faf-f169-52ea-b026-259f8779cfab
-- title:
--   P2 M Lateral Theory Div Db Deg Poly  not li iff 0f657891fb24: P2 M Lateral Theory Div Db Deg Poly  not li iff 0f657891fb24
-- statement:
--   The P2 M Lateral Theory Div Db Deg Poly  not li iff 0f657891fb24 construction uses the P2 M Lateral Theory Div Db Deg Poly  not li iff 0f657891fb24 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DegPoly2.lean#L37-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DegPoly2.lean#L37-L54

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_20.hex_98.Def_Development_EtaleCohomology_DivisorCycles_DegPoly2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.DegPoly₂

theorem P2M_LateralTheory_DivDb_DegPoly__not_li_iff_0f657891fb24 {F ι : Type*} [Field F] [Fintype ι] {k : ℕ} (v : Fin k → ι → F) :
    ¬ LinearIndependent F v ↔ ∀ l : Fin k → ι, (Matrix.of fun a b => v b (l a)).det = 0 := by sorry

alias «LateralTheory».«DivDb».«DegPoly₂».«not_li_iff» := P2M_LateralTheory_DivDb_DegPoly__not_li_iff_0f657891fb24

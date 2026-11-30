-- Prove2me | Theorems.hex_b3.hex_e9.Thm_LateralTheory_Fin_SStein_stein_statement_holds
-- name    : LateralTheory.Fin.SStein.stein_statement_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:50:21.178588+00:00
-- url     : https://prove2.me/theorems/b3e96103-8cf2-506c-9ad7-34ef33805f8a
-- title:
--   SStein: stein statement holds
-- statement:
--   The SStein construction uses the stein statement holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/FinSStein.lean#L4-L5
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/FinSStein.lean#L4-L5

import Definitions.hex_6f.hex_fb.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SSteinTPf
import Definitions.hex_31.hex_6a.Def_Development_EtaleCohomology_CyclotomicDiscriminants_FinSStein
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.SStein

theorem LateralTheory.Fin.SStein.stein_statement_holds : UpperTheory.V.ZK.SStein := by sorry

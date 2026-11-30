-- Prove2me | Theorems.hex_78.hex_28.Thm_LateralTheory_Q_SRelT_gen_zmod
-- name    : LateralTheory.Q.SRelT.gen_zmod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:58:21.819159+00:00
-- url     : https://prove2.me/theorems/78289e7b-2569-5ea0-869b-5460124b7f9d
-- title:
--   SRel T: gen zmod
-- statement:
--   The SRel T construction uses the gen zmod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SRelTPf.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SRelTPf.lean#L25-L26

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_4a.hex_42.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SZcTPf
import Definitions.hex_7e.hex_5f.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SChainPf
import Definitions.hex_35.hex_84.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SRelTPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.Q LateralTheory.Q.SRelT
open UpperTheory.V.ZK

theorem LateralTheory.Q.SRelT.gen_zmod (q : ℕ) : Gen (ZMod q) 1 := by sorry

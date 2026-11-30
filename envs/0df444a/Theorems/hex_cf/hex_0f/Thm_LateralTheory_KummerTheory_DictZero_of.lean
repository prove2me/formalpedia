-- Prove2me | Theorems.hex_cf.hex_0f.Thm_LateralTheory_KummerTheory_DictZero_of
-- name    : LateralTheory.KummerTheory.DictZero_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:44:18.848891+00:00
-- url     : https://prove2.me/theorems/cf0f2d67-2c57-59d8-8a6c-909dc04a10ac
-- title:
--   Kummer Theory: Dict Zero of
-- statement:
--   The Kummer Theory construction uses the Dict Zero of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DictZeroPf.lean#L20-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DictZeroPf.lean#L20-L49

import Definitions.hex_1b.hex_f6.Def_Development_EtaleCohomology_KummerTheory_DictPf
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_30.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainExistsOfEvalData
import Definitions.hex_c7.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainExistsFromNaturalSections
import Definitions.hex_60.hex_82.Def_Development_EtaleCohomology_KummerTheory_DictZeroPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.KummerTheory.DZ LateralTheory.EtaleFoundations

theorem LateralTheory.KummerTheory.DictZero_of : LateralTheory.KummerTheory.DictZero := by sorry

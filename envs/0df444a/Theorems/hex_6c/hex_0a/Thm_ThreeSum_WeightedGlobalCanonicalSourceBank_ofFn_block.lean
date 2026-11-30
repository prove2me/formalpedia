-- Prove2me | Theorems.hex_6c.hex_0a.Thm_ThreeSum_WeightedGlobalCanonicalSourceBank_ofFn_block
-- name    : ThreeSum.WeightedGlobalCanonicalSourceBank.ofFn_block
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T16:05:57.351713+00:00
-- url     : https://prove2.me/theorems/6c0afb13-cada-44b3-94bb-dc2f9c1cf371
-- title:
--   Weighted Global Canonical Source Bank: of Fn block
-- statement:
--   The Weighted Global Canonical Source Bank construction uses the of Fn block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryCanonicalSourceBank.lean#L27-L33
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryCanonicalSourceBank.lean#L27-L33

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_a2.hex_75.Def_Submission_Weighted_Global_TernaryCanonicalTupleCodes
import Definitions.hex_38.hex_e1.Def_Submission_Weighted_Global_TernaryNativeBlockPairs
import Definitions.hex_53.hex_5c.Def_Submission_Weighted_Global_TernaryTupleDictionaryDecode
import Definitions.hex_ce.hex_c4.Def_Submission_Weighted_Global_DimensionBounds
import Definitions.hex_95.hex_4c.Def_Submission_Weighted_Global_LightTernaryPrefixSetup
import Definitions.hex_20.hex_8b.Def_Submission_Weighted_Global_TernaryCanonicalSourceBank
import Theorems.hex_a0.hex_07.Thm_Light_Ends_block

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalCanonicalSourceBank
open TernaryJointType TernaryCanonicalDictionaries WeightedGlobalRepeatedWords
open WeightedGlobalTupleDictionaryDecode TernaryCodeSemantics WeightedAddresses
open TernaryCoverLocal TernaryFixedDictionaries WeightedGlobalLocalParameters
attribute [local instance] Classical.propDecidable
variable {p m F r : ℕ} [Fact p.Prime]

theorem ThreeSum.WeightedGlobalCanonicalSourceBank.ofFn_block (right : Bool)
    (maps : Fin F→TernaryCoverHashes.Coordinate (Fin (fixedLength m))→ZMod p)
    (B : ℕ) (j : Fin ((records (α := fixedAlpha m) right maps B).length^r)) :
    List.ofFn (block right maps B j)=decode (records (α := fixedAlpha m) right maps B) r j := by sorry

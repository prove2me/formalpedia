-- Prove2me | Theorems.hex_5d.hex_b4.Thm_ThreeSum_TernaryCanonicalDictionaries_mapCode_bound
-- name    : ThreeSum.TernaryCanonicalDictionaries.mapCode_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T09:01:57.77532+00:00
-- url     : https://prove2.me/theorems/5db412e2-9019-4daf-8553-7328aabc7807
-- title:
--   Ternary Canonical Dictionaries: map Code bound
-- statement:
--   The Ternary Canonical Dictionaries construction uses the map Code bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryCanonicalDictionaries.lean#L55-L58
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryCanonicalDictionaries.lean#L55-L58

import Definitions.hex_5d.hex_59.Def_Submission_ThreeSum_TernaryFixedDictionaries
import Definitions.hex_1f.hex_91.Def_Submission_ThreeSum_LightTernaryParallelDictionaries
import Definitions.hex_12.hex_2a.Def_Submission_ThreeSum_TernaryWantedLittleEndian
import Definitions.hex_5c.hex_72.Def_Submission_ThreeSum_TernaryBankEnumeration
import Definitions.hex_27.hex_6f.Def_Submission_ThreeSum_TernaryCanonicalDictionaries
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.TernaryCanonicalDictionaries
open Finset Light RadixKeyLists TernaryFixedDictionaries TernaryJointType
variable {L p : ℕ} [Fact p.Prime] {α : DigitType}
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem ThreeSum.TernaryCanonicalDictionaries.mapCode_bound (r : SourceRecord L α I) : |mapCode r| ≤ (Fintype.card I : ℤ) := by sorry

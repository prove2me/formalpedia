-- Prove2me | Theorems.hex_52.hex_b7.Thm_P2M_GlobalTheory_CrisMaps__B_sigA_bc3c4db3c3c6
-- name    : P2M_GlobalTheory_CrisMaps__B_sigA_bc3c4db3c3c6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:32:01.718337+00:00
-- url     : https://prove2.me/theorems/52b7c829-f4e5-5061-b25b-80d4d29a9728
-- title:
--   P2 M Global Theory Cris Maps  B sig A bc3c4db3c3c6: P2 M Global Theory Cris Maps  B sig A bc3c4db3c3c6
-- statement:
--   The P2 M Global Theory Cris Maps  B sig A bc3c4db3c3c6 construction uses the P2 M Global Theory Cris Maps  B sig A bc3c4db3c3c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrisMapsLoc.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrisMapsLoc.lean#L30-L32

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CrisMaps
open Formalism GlobalTheory.MemLoc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_CrisMaps__B_sigA_bc3c4db3c3c6 (g : Per.Gq l) (x : Per.Acris l) :
    Per.σB g (algebraMap (Per.Acris l) (Per.Bcris l) x) = algebraMap (Per.Acris l) (Per.Bcris l) (sigA g x) := by sorry

alias «GlobalTheory».«CrisMaps».«σB_sigA» := P2M_GlobalTheory_CrisMaps__B_sigA_bc3c4db3c3c6

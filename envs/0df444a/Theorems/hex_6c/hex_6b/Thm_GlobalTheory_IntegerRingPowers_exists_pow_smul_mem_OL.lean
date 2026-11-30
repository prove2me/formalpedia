-- Prove2me | Theorems.hex_6c.hex_6b.Thm_GlobalTheory_IntegerRingPowers_exists_pow_smul_mem_OL
-- name    : GlobalTheory.IntegerRingPowers.exists_pow_smul_mem_OL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:09:00.57994+00:00
-- url     : https://prove2.me/theorems/6c6b8276-7344-5d63-959a-488bdb2a05f0
-- title:
--   Integer Ring Powers: exists pow smul mem OL
-- statement:
--   The Integer Ring Powers construction uses the exists pow smul mem OL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowSmulMemOL.lean#L10-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowSmulMemOL.lean#L10-L26

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_53.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSmulMemOL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntegerRingPowers
open Formalism.BasicNotions

theorem GlobalTheory.IntegerRingPowers.exists_pow_smul_mem_OL {l : ℕ} [Fact (Nat.Prime l)] (LL : Loc.FinExt l) (a : ↥LL.1) :
    ∃ n : ℕ, (l : ↥LL.1) ^ n * a ∈ Loc.OL LL := by sorry

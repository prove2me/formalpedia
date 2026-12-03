-- Prove2me | Theorems.hex_6e.hex_94.Thm_GlobalTheory_MemLoc_exists_iota_cris_dR
-- name    : GlobalTheory.MemLoc.exists_iota_cris_dR
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:33:32.901184+00:00
-- url     : https://prove2.me/theorems/6e94784a-965a-5ea8-b6c3-823cd3197e16
-- title:
--   Mem Loc: exists iota cris d R
-- statement:
--   The Mem Loc construction uses the exists iota cris d R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInjectiveBcrisToBdR.lean#L58-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInjectiveBcrisToBdR.lean#L58-L69

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_c0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AinfIsDomainAndAinfInvPInjectiveStatement
import Definitions.hex_17.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraMapAinfInvPrimeBdRPlusInjectiveStatement
import Definitions.hex_19.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsFieldStatement
import Definitions.hex_a9.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisToBdRPlusInjectiveStatement
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_7c.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInjectiveBcrisToBdR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc

theorem GlobalTheory.MemLoc.exists_iota_cris_dR : ∀ (l : ℕ) [Fact l.Prime], ∀ j : Per.Acris l →+* Per.BdRp l, IsCrisP j →
    ∃ ι : Per.Bcris l →+* Per.BdR l, (∀ x : Per.Acris l, ι (algebraMap (Per.Acris l) (Per.Bcris l) x) =
      algebraMap (Per.BdRp l) (Per.BdR l) (j x)) ∧ Function.Injective ι := by sorry

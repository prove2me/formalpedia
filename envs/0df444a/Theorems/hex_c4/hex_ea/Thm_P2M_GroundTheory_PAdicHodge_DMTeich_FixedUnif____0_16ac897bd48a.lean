-- Prove2me | Theorems.hex_c4.hex_ea.Thm_P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif____0_16ac897bd48a
-- name    : P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif____0_16ac897bd48a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:47:33.103818+00:00
-- url     : https://prove2.me/theorems/c4eadc11-e182-4ecd-8c4c-c90ec11df8b3
-- title:
--   P2 M Ground Theory PAdic Hodge DMTeich Fixed Unif    0 16ac897bd48a: P2 M Ground Theory PAdic Hodge DMTeich Fixed Unif    0 16ac897bd48a
-- statement:
--   The P2 M Ground Theory PAdic Hodge DMTeich Fixed Unif    0 16ac897bd48a construction uses the P2 M Ground Theory PAdic Hodge DMTeich Fixed Unif    0 16ac897bd48a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L88-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L88-L88

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.DMTeich.FixedUnif
variable {F : T.TeichFrob} (U : FixedUnif F)

theorem P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif____0_16ac897bd48a : F.φ U.ϖ0 = U.ϖ0 := by sorry

alias «GroundTheory».«PAdicHodge».«DMTeich».«FixedUnif».«φ_ϖ0» := P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif____0_16ac897bd48a

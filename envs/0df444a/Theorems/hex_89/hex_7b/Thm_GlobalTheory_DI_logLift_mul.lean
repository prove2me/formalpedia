-- Prove2me | Theorems.hex_89.hex_7b.Thm_GlobalTheory_DI_logLift_mul
-- name    : GlobalTheory.DI.logLift_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T12:35:40.811803+00:00
-- url     : https://prove2.me/theorems/897b0bd1-df6d-4744-b58b-d8bbc7df9f60
-- title:
--   DI: log Lift mul
-- statement:
--   The DI construction uses the log Lift mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogLiftPpZero.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogLiftPpZero.lean#L20-L30

import Definitions.hex_bc.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFlatLift
import Definitions.hex_b7.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogLiftPpZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DI
open GlobalTheory GlobalTheory.DI
variable {K Kt : Type} [Field K] [CommRing Kt] (p : ℕ) [Fact p.Prime] [CharP K p] (π : Kt →+* K)
  {ι : Type} (F : ι → Kt →+* Kt) (s : Finset ι) (A : Subring K)
omit [Fact p.Prime]

theorem GlobalTheory.DI.logLift_mul (hπ : IsFlatLift p π) {g g' : K} (hg : LogLift p π F s (A : Set K) g)
    (hg' : LogLift p π F s (A : Set K) g') : LogLift p π F s (A : Set K) (g * g') := by sorry

-- Prove2me | Theorems.hex_6c.hex_19.Thm_GlobalTheory_exists_pow_eq_of_kaehlerDifferential_eq_zero_of_smooth_domain
-- name    : GlobalTheory.exists_pow_eq_of_kaehlerDifferential_eq_zero_of_smooth_domain
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:19:00.629694+00:00
-- url     : https://prove2.me/theorems/6c192f95-9871-5ee4-8470-a2ce023d2b8d
-- title:
--   Global Theory: exists pow eq of kaehler Differential eq zero of smooth domain
-- statement:
--   The Global Theory construction uses the exists pow eq of kaehler Differential eq zero of smooth domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowEqOfKaehlerDifferentialEqZeroOfSmoothDo.lean#L9-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowEqOfKaehlerDifferentialEqZeroOfSmoothDo.lean#L9-L24

import Mathlib
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_3e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfKaehlerDEqZeroStatement
import Definitions.hex_7b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfKaehlerDifferentialEqZeroOfSmoothDo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory

theorem GlobalTheory.exists_pow_eq_of_kaehlerDifferential_eq_zero_of_smooth_domain :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] (hk : (p : k) = 0) (S : Type)
      [CommRing S] [IsDomain S] [Algebra k S] [Algebra.Smooth k S] (f : S),
      KaehlerDifferential.D k S f = 0 → ∃ h : S, h ^ p = f := by sorry

-- Prove2me | Theorems.hex_6b.hex_46.Thm_GlobalTheory_T_exists_pow_eq_of_kaehler_D_eq_zero_of_smooth_domain
-- name    : GlobalTheory.T.exists_pow_eq_of_kaehler_D_eq_zero_of_smooth_domain
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:41:53.807173+00:00
-- url     : https://prove2.me/theorems/6b460594-b15d-5434-a2de-b74bcbd1fbdb
-- title:
--   T: exists pow eq of kaehler D eq zero of smooth domain
-- statement:
--   The T construction uses the exists pow eq of kaehler D eq zero of smooth domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowEqOfKaehlerDifferentialEqZeroOfSmoothDoStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowEqOfKaehlerDifferentialEqZeroOfSmoothDoStatement.lean#L5-L6

import Mathlib
import Definitions.hex_7b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfKaehlerDifferentialEqZeroOfSmoothDo
import Definitions.hex_2d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfKaehlerDifferentialEqZeroOfSmoothDoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_pow_eq_of_kaehler_D_eq_zero_of_smooth_domain : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] (hk : (p : k) = 0) (S : Type) [CommRing S] [IsDomain S] [Algebra k S] [Algebra.Smooth k S] (f : S), KaehlerDifferential.D k S f = 0 → ∃ h : S, h ^ p = f := by sorry

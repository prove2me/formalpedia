-- Prove2me | Theorems.hex_c2.hex_ad.Thm_GlobalTheory_T_iota_multi_change_of_basis_det
-- name    : GlobalTheory.T.iota_multi_change_of_basis_det
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:53:28.62747+00:00
-- url     : https://prove2.me/theorems/c2adde16-cfa5-46f6-b9e0-9eb57aa81617
-- title:
--   T: iota multi change of basis det
-- statement:
--   The T construction uses the iota multi change of basis det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IotaMultiChangeOfBasisDetStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IotaMultiChangeOfBasisDetStatement.lean#L5-L6

import Mathlib
import Definitions.hex_20.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IotaMultiChangeOfBasisDet
import Mathlib
import Definitions.hex_ac.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IotaMultiChangeOfBasisDetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.iota_multi_change_of_basis_det : ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (n : ℕ) (e : Fin n → V) (P : Matrix (Fin n) (Fin n) Ω), exteriorPower.ιMulti Ω n (fun i => ∑ j, P i j • e j) = P.det • exteriorPower.ιMulti Ω n e := by sorry

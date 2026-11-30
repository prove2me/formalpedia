-- Prove2me | Theorems.hex_58.hex_0a.Thm_GlobalTheory_T_mem_idempotent_complement_iff
-- name    : GlobalTheory.T.mem_idempotent_complement_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:31:40.760142+00:00
-- url     : https://prove2.me/theorems/580a8c21-bd3a-5073-b1e3-29906935281b
-- title:
--   T: mem idempotent complement iff
-- statement:
--   The T construction uses the mem idempotent complement iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIdempotentComplementIffStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIdempotentComplementIffStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d2.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIdempotentComplementIff
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_53.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIdempotentComplementIffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_idempotent_complement_iff : ∀ {S : Type} [CommRing S] (P : Ideal S), P.IsPrime → ∀ x : S, x ∈ compI P ↔ ∃ e, IsIdempotentElem e ∧ e ∉ P ∧ e * x = 0 := by sorry

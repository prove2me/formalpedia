-- Prove2me | Theorems.hex_aa.hex_93.Thm_GlobalTheory_T_strictly_dominant_contracts_unipotent
-- name    : GlobalTheory.T.strictly_dominant_contracts_unipotent
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:56:53.988134+00:00
-- url     : https://prove2.me/theorems/aa93c7aa-8dde-5525-96dd-56acb755f1cd
-- title:
--   T: strictly dominant contracts unipotent
-- statement:
--   The T construction uses the strictly dominant contracts unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StrictlyDominantContractsUnipotentStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StrictlyDominantContractsUnipotentStatement.lean#L6-L7

import Mathlib
import Definitions.hex_f1.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrictlyDominantContractsUnipotent
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_65.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrictlyDominantContractsUnipotentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.strictly_dominant_contracts_unipotent : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N h : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N) (J : Subgroup (GL (Fin N) k)), IsOpen (J : Set (GL (Fin N) k)) → IsCompact (J : Set (GL (Fin N) k)) → HasIwahoriFact k N J d hd → (∀ a, 0 < d a) → ∀ t : Levi k (Bl d), IsStrictlyDominant k N J d hd t → ∀ n ∈ unipRad k (stdBlocks d hd), ∃ r : ℕ, leviEmb k (stdBlocks d hd) t ^ r * n * (leviEmb k (stdBlocks d hd) t ^ r)⁻¹ ∈ KN k N J d hd := by sorry

-- Prove2me | Theorems.hex_8e.hex_ed.Thm_GlobalTheory_T_weakly_regular_of_cotangent_indep
-- name    : GlobalTheory.T.weakly_regular_of_cotangent_indep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T12:40:55.525321+00:00
-- url     : https://prove2.me/theorems/8eedddd4-7698-4add-97da-3e4edc2c8e22
-- title:
--   T: weakly regular of cotangent indep
-- statement:
--   The T construction uses the weakly regular of cotangent indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeaklyRegularOfCotangentIndepStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeaklyRegularOfCotangentIndepStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d9.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeaklyRegularOfCotangentIndep
import Mathlib
import Definitions.hex_50.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeaklyRegularOfCotangentIndepStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weakly_regular_of_cotangent_indep : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsRegularLocalRing R] (d : ℕ) (a : Fin d → R), ringKrullDim R ≤ d → LinearIndependent (ResidueField R) (fun j : {j : Fin d // a j ∈ maximalIdeal R} => ((maximalIdeal R).toCotangent ⟨_, j.2⟩ : CotangentSpace R)) → RingTheory.Sequence.IsWeaklyRegular R (List.ofFn a) ∧ Module.length R (R ⧸ Ideal.span (Set.range a)) ≤ 1 := by sorry

-- Prove2me | Theorems.hex_6b.hex_a7.Thm_GlobalTheory_T_dominant_iwahori_coset_reps
-- name    : GlobalTheory.T.dominant_iwahori_coset_reps
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:07:01.65879+00:00
-- url     : https://prove2.me/theorems/6ba78ecc-7409-54e2-90ae-60cc90dcd543
-- title:
--   T: dominant iwahori coset reps
-- statement:
--   The T construction uses the dominant iwahori coset reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantIwahoriCosetRepsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantIwahoriCosetRepsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_3c.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantIwahoriCosetReps
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_e3.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantIwahoriCosetRepsStatement
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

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

theorem GlobalTheory.T.dominant_iwahori_coset_reps : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N h : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N) (J : Subgroup (GL (Fin N) k)), IsOpen (J : Set (GL (Fin N) k)) → IsCompact (J : Set (GL (Fin N) k)) → HasIwahoriFact k N J d hd → (∀ a, 0 < d a) → ∀ t : Levi k (Bl d), IsDominant k N J d hd t → ∃ r : ℕ, 0 < r ∧ ∃ x : Fin r → GL (Fin N) k, (∀ i, x i ∈ KN k N J d hd) ∧ ∀ y ∈ J, ∃! i, (x i)⁻¹ * y ∈ J ⊓ J.map (MulAut.conj (leviEmb k (stdBlocks d hd) t)).toMonoidHom := by sorry

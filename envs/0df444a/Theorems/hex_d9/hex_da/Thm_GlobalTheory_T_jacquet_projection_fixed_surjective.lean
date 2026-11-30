-- Prove2me | Theorems.hex_d9.hex_da.Thm_GlobalTheory_T_jacquet_projection_fixed_surjective
-- name    : GlobalTheory.T.jacquet_projection_fixed_surjective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:13:53.101346+00:00
-- url     : https://prove2.me/theorems/d9da47ef-c682-5bfe-a062-95fddb379ba2
-- title:
--   T: jacquet projection fixed surjective
-- statement:
--   The T construction uses the jacquet projection fixed surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetProjectionFixedSurjectiveStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetProjectionFixedSurjectiveStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c8.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetProjectionFixedSurjective
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_9b.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetProjectionFixedSurjectiveStatement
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

theorem GlobalTheory.T.jacquet_projection_fixed_surjective : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N h : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N) (J : Subgroup (GL (Fin N) k)), IsOpen (J : Set (GL (Fin N) k)) → IsCompact (J : Set (GL (Fin N) k)) → HasIwahoriFact k N J d hd → (∀ a, 0 < d a) → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → ∀ v : fixed π J, (Submodule.Quotient.mk (v : V) : Jacquet π (unipRad k (stdBlocks d hd))) ∈ fixed (jac (stdBlocks d hd) π) (KM k N J d hd) := by sorry

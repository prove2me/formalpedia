-- Prove2me | Theorems.hex_6d.hex_d1.Thm_GlobalTheory_T_exists_hodgeSequence_first_map_lattice
-- name    : GlobalTheory.T.exists_hodgeSequence_first_map_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:27:43.698047+00:00
-- url     : https://prove2.me/theorems/6dd1b9e3-db67-5755-9618-d3c2770c3e9d
-- title:
--   T: exists hodge Sequence first map lattice
-- statement:
--   The T construction uses the exists hodge Sequence first map lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHodgeSequenceFirstMapLatticeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHodgeSequenceFirstMapLatticeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_8c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHodgeSequenceFirstMapLattice
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_6f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHodgeSequenceFirstMapLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_hodgeSequence_first_map_lattice : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ (G : PDivGroup p O), HasDatum hε G → ∀ (M : Type) [AddCommGroup M] [Module O M] (r : latt G →ₛₗ[WittVector.fontaineTheta O p] M) (π : M →ₗ[O] G.dual.Lie), Function.Surjective r → (∀ m, r m = 0 ↔ ∃ n, m = xi ε • n) → (∀ (y : latt G) t, π (r y) (hodgeTate G t) = WittVector.fontaineTheta O p (y.1 t)) → ∃ ι : G.omega →ₗ[O] M, Function.Injective ι ∧ Function.Exact ι π ∧ (∀ (χ : G.dual.Tate) (y : latt G), (∀ t, y.1 t = Sandwich.mu ε * ofPadic p O (epsPairing hε G t χ)) → ι (dlog G χ) = r y) := by sorry

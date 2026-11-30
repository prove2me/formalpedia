-- Prove2me | Theorems.hex_bd.hex_96.Thm_BinaryCubeEnvelope_one_maximum_exponential_envelope
-- name    : BinaryCubeEnvelope.one_maximum_exponential_envelope
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:25:41.654949+00:00
-- url     : https://prove2.me/theorems/bd965e60-4e01-5031-afec-d2ba04270a99
-- title:
--   A linear Boolean IPS certificate with a single maximal support exponent and exponentially many gate-wise tests
-- statement:
--   For the n negative units and the all-positive clause over the binary field, the displayed certificate has 4n+5 expression nodes and syntactic degree max(1,n). It vanishes on zero placeholders and equals one on substitution of the axioms. The cancellation-blind lower support envelope of the resulting identity contains exactly the 2^n binary exponent vectors and has a single coordinatewise maximum. This is not a lower bound on general verification.
-- source:
--   Formalized research result, inventory entry P06-20.

import Definitions.hex_3d.hex_76.Def_B66P0620
open BinaryCubeEnvelope

theorem BinaryCubeEnvelope.one_maximum_exponential_envelope (n : Nat) {R : Type} [Lean.Grind.CommRing R] [Lean.Grind.IsCharP R 2] (v : Fin n → R) : BinaryCubeEnvelope.nodes (BinaryCubeEnvelope.certificate (BinaryCubeEnvelope.listVars n)) = 4*n+5 ∧ BinaryCubeEnvelope.degree (BinaryCubeEnvelope.certificate (BinaryCubeEnvelope.listVars n)) = max 1 n ∧ BinaryCubeEnvelope.value (fun _ : Option (Fin n) => (0:R)) (BinaryCubeEnvelope.certificate (BinaryCubeEnvelope.listVars n)) = 0 ∧ BinaryCubeEnvelope.value (fun o => o.elim (BinaryCubeEnvelope.positiveAxiom (BinaryCubeEnvelope.listVars n) v) v) (BinaryCubeEnvelope.certificate (BinaryCubeEnvelope.listVars n)) = 1 ∧ (∀ e : Fin n → Nat, e ∈ BinaryCubeEnvelope.gateEnvelope n ↔ ∀ i, e i ≤ 1) ∧ Nat.card {e // e ∈ BinaryCubeEnvelope.gateEnvelope n} = 2^n := by sorry

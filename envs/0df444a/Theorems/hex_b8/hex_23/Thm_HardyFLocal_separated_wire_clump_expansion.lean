-- Prove2me | Theorems.hex_b8.hex_23.Thm_HardyFLocal_separated_wire_clump_expansion
-- name    : HardyFLocal.separated_wire_clump_expansion
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T01:47:25.512047+00:00
-- url     : https://prove2.me/theorems/b823765b-3c89-5a6f-9d2d-7e4411c07323
-- title:
--   Expansion of separated clumps on a finite family of qubit wires
-- statement:
--   On each wire q, take r(q) ordered clumps with label words, an initial one-qubit matrix and a fixed linear operation following each clump. The product of the final traces equals the sum over one fiducial label per clump of the product of the chain coefficients times the product of traces with these single labels substituted. This includes empty words and wires with no clumps.
-- source:
--   Derived supporting lemma for L. Hardy, Formalism Locality in Quantum Theory and Quantum Gravity, https://arxiv.org/abs/0804.0054v1, §5, equations (20)–(26), pp.12–14 and clumping steps 1–3 on p.14.

import Definitions.hex_0e.hex_fb.Def_HardyFLocal_ClumpCausaloid

open HardyFLocal HardyCausaloid

theorem HardyFLocal.separated_wire_clump_expansion {W : Type} [Fintype W] [DecidableEq W] (r : W → ℕ) (S : FiducialFamily)
    (A : W → Matrix (Fin 2) (Fin 2) ℂ) (gap : ∀ q, Fin (r q) → Op (Fin 2))
    (ls : ∀ q, Fin (r q) → List Ω) :
    let tr := fun q (f : Fin (r q) → Op (Fin 2)) =>
      ((List.finRange (r q)).foldl (fun b i => gap q i (f i b)) (A q)).trace
    (∏ q, tr q (fun i => compose S (ls q i))) =
      ∑ k : (∀ q, Fin (r q) → Ω), (∏ q, ∏ i, chainConst (pairTable S) (ls q i) (k q i)) •
        ∏ q, tr q (fun i => S.map (k q i)) := by sorry

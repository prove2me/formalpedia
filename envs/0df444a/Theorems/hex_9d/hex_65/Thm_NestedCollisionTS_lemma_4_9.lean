-- Prove2me | Theorems.hex_9d.hex_65.Thm_NestedCollisionTS_lemma_4_9
-- name    : NestedCollisionTS.lemma_4_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:09:51.596117+00:00
-- url     : https://prove2.me/theorems/9d651866-4083-5d80-8b10-4bacf4f5316d
-- title:
--   Lemma 4.9 — CPhO and the compressed Hadamard oracle HaO give identical outputs
-- statement:
--   **Lemma 4.9** (arXiv:2602.23763v3, p. 19). The output of a quantum algorithm $\mathcal A$ with the compressed phase oracle equals its output with the compressed Hadamard oracle.
--
--   Lean: $\mathcal A$ (unitaries $U_0,\dots,U_T$) with $\mathsf{CPhO}$ from $|\perp,\dots,\perp\rangle$, and with $\mathsf{HaO}$ from $|0,\dots,0\rangle$ (in the Hadamard basis $|\hat0\rangle=|\perp\rangle$). For every $r$, the probability that the measurement of $R$ gives $r$ is the same.
--
--   Differences from the source:
--   - generalization: initial state |0⟩ of XUWR → any initial unit vector of XUWR; reason: contains the paper's case
--   - encoding: HaO uses the database register "under a different basis" (p. 18) → HaO acts on a database D : [M] → [2^k] started at |0…0⟩ by D ↦ D ⊕ (x, u); reason: the paper's definition of HaO (p. 18) and its initial state (p. 53, |0̂⟩ = |⊥⟩)
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Lemma 4.9, p. 19

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Lemma 4.9** (arXiv:2602.23763v3, p. 19). Let `𝒜` be an (unbounded) quantum algorithm making
oracle queries. The output of `𝒜` given access to the compressed phase oracle is exactly identical
to the output of `𝒜` given access to a compressed Hadamard oracle.

`𝒜` with `CPhO` starts from the empty database `|⊥, …, ⊥⟩`; with `HaO` the database is in the
Hadamard basis (`|0̂⟩ = |⊥⟩`), i.e. it starts from `|0, …, 0⟩` and `HaO` xors `(x, u)` into it
(pp. 18-19). The distributions of the measurement of `R` coincide. -/
theorem lemma_4_9 {M W R : Type} [Fintype M] [DecidableEq M] [Fintype W] [DecidableEq W]
    [Fintype R] [DecidableEq R] {k T : ℕ} (A : UAlg M W R k T) (r : R) :
    outProb (A.final (cPhO (W := W) (R := R) (k := k) (some : M → Option M)) (fun _ => none)) r =
      outProb (A.final (haO (W := W) (R := R) (k := k) (some : M → Option M)) (fun _ => 0)) r := by sorry

end NestedCollisionTS

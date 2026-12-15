-- Prove2me | Theorems.hex_a1.hex_21.Thm_OracleDistill_lemma_36
-- name    : OracleDistill.lemma_36
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:53:30.724704+00:00
-- url     : https://prove2.me/theorems/a121fb33-42bd-5674-ad92-c67b9e450d35
-- title:
--   Lemma 36 — query power on z bounded by the Christoffel function ΛC(z)
-- statement:
--   (Pointwise bound on query power; arXiv:2609.31596v1, Lemma 36, p. 81). Let `P` satisfy the KLC for `r` errors with KL matrix `C`. Then for every `z ∈ {0,1}^n`, `P Π_z P ⪯ Λ_C(z) P` (F9). (Löwner order: `Λ_C(z) P − P Π_z P` is positive semidefinite.)
--
--   Differences from the source:
--   - encoding: P Π_z P ⪯ Λ_C(z) P → (Λ_C(z) • P − P Π_z P).PosSemidef; Λ_C(z) = christoffel C z, an infimum of Re uᵀCu over real u with uᵀv(z) = 1; reason: Löwner order; C is real (Lemma 35)
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 36, p. 81

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 36** (Pointwise bound on query power; arXiv:2609.31596v1, Lemma 36, p. 81). Let `P` satisfy
the KLC for `r` errors with KL matrix `C`. Then for every `z ∈ {0,1}^n`, `P Π_z P ⪯ Λ_C(z) P` (F9).
(Löwner order: `Λ_C(z) P − P Π_z P` is positive semidefinite.) -/
theorem lemma_36 {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (r : ℕ)
    (P : Matrix (Bits n × E) (Bits n × E) ℂ) (hP : IsProj P) (C : Matrix (Kr n r) (Kr n r) ℂ)
    (hKLC : KLC r P C) (z : Bits n) :
    ((christoffel C z : ℂ) • P - P * piOn z * P).PosSemidef := by sorry

end OracleDistill

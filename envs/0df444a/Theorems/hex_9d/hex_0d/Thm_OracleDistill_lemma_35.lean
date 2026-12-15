-- Prove2me | Theorems.hex_9d.hex_0d.Thm_OracleDistill_lemma_35
-- name    : OracleDistill.lemma_35
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:53:30.207685+00:00
-- url     : https://prove2.me/theorems/9d0d7d71-9d6a-5ff2-bbd6-1b1f2c897280
-- title:
--   Lemma 35 — KL matrix = Σ_z pψ(z)v(z)v(z)ᵀ, PSD
-- statement:
--   (KL matrices are structured; arXiv:2609.31596v1, Lemma 35, p. 81). Let `P` satisfy the KLC for `r` errors with KL matrix `C`. Then for every normalized vector `|ψ⟩` in the range of `P`, `C = ∑_z p_ψ(z) v(z)v(z)ᵀ`, `p_ψ(z) = ⟨ψ|Π_z|ψ⟩` (F6). In particular, `C` is positive semidefinite, and the right-hand side is the same for every choice of `|ψ⟩` in the codespace. (`P` is an orthogonal projector on `Bits n × E`, the `Z` errors act on the `n` designated qubits.)
--
--   Differences from the source:
--   - encoding: P satisfies the KLC for r errors with KL matrix C → IsProj P and KLC r P C on Bits n × E with a complex KL matrix; the conclusion casts the real right-hand side to ℂ; reason: the KL matrix is complex in (A1); the lemma proves it real
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 35, p. 81

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 35** (KL matrices are structured; arXiv:2609.31596v1, Lemma 35, p. 81). Let `P` satisfy the
KLC for `r` errors with KL matrix `C`. Then for every normalized vector `|ψ⟩` in the range of `P`,
`C = ∑_z p_ψ(z) v(z)v(z)ᵀ`, `p_ψ(z) = ⟨ψ|Π_z|ψ⟩` (F6). In particular, `C` is positive semidefinite,
and the right-hand side is the same for every choice of `|ψ⟩` in the codespace.
(`P` is an orthogonal projector on `Bits n × E`, the `Z` errors act on the `n` designated qubits.) -/
theorem lemma_35 {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (r : ℕ)
    (P : Matrix (Bits n × E) (Bits n × E) ℂ) (hP : IsProj P) (C : Matrix (Kr n r) (Kr n r) ℂ)
    (hKLC : KLC r P C) (ψ : Bits n × E → ℂ) (hψ : IsUnitVec ψ) (hψP : P *ᵥ ψ = ψ) :
    C = (Matrix.of fun a b : Kr n r => ∑ z : Bits n,
      (((ip ψ (piOn z *ᵥ ψ)).re * vchar r z a * vchar r z b : ℝ) : ℂ)) ∧ C.PosSemidef := by sorry

end OracleDistill

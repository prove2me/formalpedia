-- Prove2me | Theorems.hex_bf.hex_0d.Thm_QCloneFan_theorem_3
-- name    : QCloneFan.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:19:33.324424+00:00
-- url     : https://prove2.me/theorems/bf0db6d2-7f4a-51e9-8fd1-3885a678952d
-- title:
--   Theorem 3 — the correlation of ρ_ab is locally broadcast by party a iff ρ_ab is classical-quantum
-- statement:
--   The correlation in a bipartite state `ρ_ab` (finite-dimensional `a`, `b`) can be locally broadcast by party `a` — some quantum operation `E_a : S(H_a) → S(H_{a1} ⊗ H_{a2})` gives `I(ρ_{a1 b}) = I(ρ_{a2 b}) = I(ρ_ab)` — if and only if `ρ_ab` is classical-quantum, `ρ_ab = Σ_i p_i |i⟩⟨i| ⊗ ρ_i^b` with `{|i⟩}` orthonormal.
--
--   Differences from the source:
--   - reading: unspecified output spaces H_{a1}, H_{a2} of E_a → arbitrary finite systems ℂ^{n₁}, ℂ^{n₂}; reason: the definition on p. 11 leaves them free; finite dimension is the standing assumption of p. 6
--   - encoding: quantum operation (finite dimension, ancilla allowed, traced out at the end) → QAlgorithms.IsChannel (a finite normalized Kraus family); reason: Stinespring/Kraus: in finite dimension the CPTP maps are exactly the Kraus families, and an ancilla traced out yields such a map
--   - encoding: E_a ⊗ I_b on ρ_ab → QFairEx.kronMap E_a id (tensor product of maps through matrix units); reason: equals E_a ⊗ id on every operator, entangled inputs included
--   - encoding: S(ρ) = −Tr ρ ln ρ → Σ −λ ln λ over the eigenvalues of the Hermitian matrix (value 0 on non-Hermitian input, never used); reason: same value on every state; the natural log of p. 10
--   - encoding: classical-quantum state (p. 10) → NoLocalBroadcast.Broadcast.IsClassicalQuantum: finite orthonormal family, probabilities, density matrices; reason: the same definition (rule-9 check in MODERATION_NOTES.md)
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Theorem 3, p. 11

import Mathlib
import Definitions.hex_9e.hex_cc.Def_QCloneFan_Broadcast

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Theorem 3** (arXiv:1301.2956v4, Sec. II.C, p. 11; Luo et al.). The correlation in a bipartite
state `ρ_ab` (finite-dimensional `a`, `b`) can be locally broadcast by party `a` — some quantum
operation `E_a : S(H_a) → S(H_{a1} ⊗ H_{a2})` gives `I(ρ_{a1 b}) = I(ρ_{a2 b}) = I(ρ_ab)` — if and only
if `ρ_ab` is classical-quantum, `ρ_ab = Σ_i p_i |i⟩⟨i| ⊗ ρ_i^b` with `{|i⟩}` orthonormal. -/
theorem theorem_3 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    IsUnilocalCorrBroadcast ρ ↔ NoLocalBroadcast.Broadcast.IsClassicalQuantum ρ := by sorry

end QCloneFan

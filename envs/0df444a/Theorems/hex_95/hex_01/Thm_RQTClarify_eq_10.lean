-- Prove2me | Theorems.hex_95.hex_01.Thm_RQTClarify_eq_10
-- name    : RQTClarify.eq_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T03:25:35.667492+00:00
-- url     : https://prove2.me/theorems/9501dd9a-aabb-533c-8094-96cd630b7862
-- title:
--   Eq. (10) — $\mathrm{RQT}|_\otimes\subsetneq\mathrm{RQT}|_{\text{op. ind.}}$: over $\mathbb R$, operationally independent sources give strictly more bilocal distributions
-- statement:
--   In the bilocal scenario over $\mathbb R$ (systems $A,B_1$ from source 1 and $B_2,C$ from source 2; Alice measures $A$ with POVMs $\{A_{a|x}\}_a$, Bob measures $B_1B_2$ jointly with a POVM $\{B_b\}_b$, Charlie measures $C$ with POVMs $\{C_{c|z}\}_c$; $p(a,b,c|x,z)=\operatorname{tr}[\omega(A_{a|x}\otimes B_b\otimes C_{c|z})]$):
--
--   1. **Inclusion.** For any finite real dimensions, setting sets, finite outcome sets and real POVMs, every distribution obtained from a product of real states $\omega=\rho_{AB_1}\otimes\sigma_{B_2C}$ (Eq. (19)) is also obtained from a real state operationally independent across $AB_1\,|\,B_2C$ (Eq. (20)).
--   2. **Strictness.** There are finite setting and outcome sets, finite real dimensions $d_A,d_{B_1},d_{B_2},d_C$, real POVMs and a real state $\omega$ operationally independent across $AB_1\,|\,B_2C$ whose distribution $p$ has no real product-source model: for every choice of finite real dimensions, every real POVMs with the same settings and outcomes and all real states $\rho_{AB_1},\sigma_{B_2C}$, the distribution (19) differs from $p$.
--
--   Hence $\mathrm{RQT}|_\otimes\subsetneq\mathrm{RQT}|_{\text{op. ind.}}$.
--
--   Differences from the source:
--   - reading: 'for some multilocal scenarios the set of distributions under I–IV + Va is provably smaller than under I–IV + Vb' (RQT|⊗ ⊂ RQT|op. ind.) → (i) inclusion of the bilocal classes for all dimensions and real POVMs; (ii) a distribution of the form (20) outside the product-source class of every finite dimension; reason: 'smaller' is inclusion plus a separating distribution; the classes are those of Eqs. (19)–(20) (Definition 1, App. A.3)
--   - generalization: for some multilocal scenario (the paper's example is the bilocal swapped-CHSH3 scenario) → the separating scenario is bilocal (Bob without setting, one joint POVM on B1B2); reason: a bilocal scenario is a multilocal scenario, so the statement implies the paper's
--   - generalization: finite setting sets (p. 13), in clause (i) → arbitrary setting types X, Z (outcome types finite); reason: specializes to finite setting sets
--   - reading: (20a) labelled p|⊗; (20b) with one pair of measurements and ∃p(r), ∃p(q) → OpIndDists via RealQT.IsOpIndep sourceCut (settings-indexed families, conditional distributions); reason: (20a) is the operationally-independent-source distribution (notation slip); the setting-indexed form of (20b) is equivalent to the single-pair form
--   - encoding: finite real Hilbert spaces and finite setting/outcome sets in clause (ii) → ℝ^d indexed by Fin d (d : Fin 4 → ℕ), sets Fin n; reason: every finite-dimensional real Hilbert space is isometric to ℝ^d and every finite set is in bijection with some Fin n
--   - encoding: operators on A ⊗ (B1 ⊗ B2) ⊗ C and on (A ⊗ B1) ⊗ (B2 ⊗ C) → matrices on the joint index ∀ i : Fin 4, κ i (bilocalEffect, sourceProduct); reason: the reindexing between the two groupings is built into the index
-- source:
--   Hoffreumon and Woods, Clarifications on the Experimental Status of Real Quantum Theory, arXiv:2610.03644v1, Eq. (10), p. 14

import Mathlib
import Definitions.hex_7a.hex_e8.Def_RQTClarify_Bilocal

namespace RQTClarify

/-- **Eq. (10)** (`RQT|⊗ ⊊ RQT|op. ind.`, p. 14). Over `ℝ`:
(i) in the bilocal scenario, for any finite dimensions, setting types, finite outcome types and real
POVMs, every distribution (19) obtainable with real product-state independent sources is
obtainable (20) with real sources operationally independent across `AB₁ | B₂C`;
(ii) the inclusion is strict: there are finite setting and outcome sets, finite real dimensions,
real POVMs `{A_{a|x}}_a`, `{B_b}_b`, `{C_{c|z}}_c` and a distribution `p` of the form (20) with
operationally independent real sources such that `p` has no product-source real model (19) in any
finite real dimensions with any real POVMs having the same settings and outcomes. -/
theorem eq_10 :
    (∀ (κ : Fin 4 → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
        (X Z α β γ : Type) [Fintype α] [Fintype β] [Fintype γ]
        (A : X → α → Matrix (κ 0) (κ 0) ℝ) (B : β → Matrix (κ 1 × κ 2) (κ 1 × κ 2) ℝ)
        (C : Z → γ → Matrix (κ 3) (κ 3) ℝ),
        (∀ x, RealQT.IsPOVM (A x)) → RealQT.IsPOVM B → (∀ z, RealQT.IsPOVM (C z)) →
        ProdDists ℝ κ A B C ⊆ OpIndDists ℝ κ A B C) ∧
    (∃ (nX nZ nα nβ nγ : ℕ) (d : Fin 4 → ℕ)
        (A : Fin nX → Fin nα → Matrix (Fin (d 0)) (Fin (d 0)) ℝ)
        (B : Fin nβ → Matrix (Fin (d 1) × Fin (d 2)) (Fin (d 1) × Fin (d 2)) ℝ)
        (C : Fin nZ → Fin nγ → Matrix (Fin (d 3)) (Fin (d 3)) ℝ),
        (∀ x, RealQT.IsPOVM (A x)) ∧ RealQT.IsPOVM B ∧ (∀ z, RealQT.IsPOVM (C z)) ∧
        ∃ p ∈ OpIndDists ℝ (fun i => Fin (d i)) A B C,
          ∀ (d' : Fin 4 → ℕ)
            (A' : Fin nX → Fin nα → Matrix (Fin (d' 0)) (Fin (d' 0)) ℝ)
            (B' : Fin nβ → Matrix (Fin (d' 1) × Fin (d' 2)) (Fin (d' 1) × Fin (d' 2)) ℝ)
            (C' : Fin nZ → Fin nγ → Matrix (Fin (d' 3)) (Fin (d' 3)) ℝ),
            (∀ x, RealQT.IsPOVM (A' x)) → RealQT.IsPOVM B' → (∀ z, RealQT.IsPOVM (C' z)) →
            p ∉ ProdDists ℝ (fun i => Fin (d' i)) A' B' C') := by sorry

end RQTClarify

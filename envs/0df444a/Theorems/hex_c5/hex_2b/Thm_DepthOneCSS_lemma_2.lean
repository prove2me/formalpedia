-- Prove2me | Theorems.hex_c5.hex_2b.Thm_DepthOneCSS_lemma_2
-- name    : DepthOneCSS.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:25.852485+00:00
-- url     : https://prove2.me/theorems/c52b5eb5-18fc-5248-a222-e793ea660752
-- title:
--   Lemma 2 — every CSS code splits across a cut as $V_NQ=\mathrm{CSS}(S_X,S_Z)\otimes\mathrm{CSS}(K_X,K_Z)$
-- statement:
--   Let $Q=\mathrm{CSS}(Q_X,Q_Z)$ be a positive CSS code on qubits split into $A$ and $B$, $C_X=Q_X$, $C_Z=Q_Z^\perp$, $\pi$ the projection onto $A$, $S_X=\pi C_X$, $S_Z=(\pi C_Z)^\perp$, $K_X=\{u:(0,u)\in C_X\}$, $K_Z=\{u:(0,u)\in C_Z\}^\perp$. Then $S_X\subseteq S_Z^\perp$, $K_X\subseteq K_Z^\perp$, and there is a twist $N$ (CNOTs from $A$ onto $B$) with $V_NQ=\mathrm{CSS}(S_X,S_Z)\otimes\mathrm{CSS}(K_X,K_Z)$; in particular $k=k_S+k_K$. Another twist $N'$ works exactly when $N'-N$ maps $S_X$ into $K_X$ and $S_Z^\perp$ into $K_Z^\perp$, and $N=0$ works exactly when $C_X=S_X\oplus K_X$ and $C_Z=S_Z^\perp\oplus K_Z^\perp$.
--
--   Differences from the source:
--   - encoding: positive CSS code CSS(S_X, S_Z) with commuting stabilizers → CSSCode (a pair of subspaces of 𝔽₂^qubits) with the hypothesis IsValid (S_X ⊆ S_Z^⊥); qubits are arbitrary finite types (seed σ, kernel κ, coupled code σ ⊕ κ); reason: standing assumption of Sec. IV A; labels 1..m, q are a naming choice
--   - reading: 'The twist may be changed by any map that sends S_X into K_X and S_Z^⊥ into K_Z^⊥' → N' works iff N' − N sends S_X into K_X and S_Z^⊥ into K_Z^⊥; reason: the proof's 'two twists give the same splitting exactly when their difference preserves the cosets' gives both directions
--   - encoding: V_N Q = CSS(S_X,S_Z) ⊗ CSS(K_X,K_Z) → V_N maps the code space of Q onto that of the product code; reason: a CSS code is fixed by its code space
-- source:
--   arXiv:2610.06730v1, Lemma 2, p. 18

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Lemma 2 (Structure of a CSS code across a cut; Appendix A 7, p. 18). Let `Q = CSS(Q_X, Q_Z)` be
a positive CSS code whose qubits are split into `A` (the qubits `σ`) and `B` (the qubits `κ`),
`C_X = Q_X`, `C_Z = Q_Z^⊥`, `π` the projection onto `A`, and
`S_X = π C_X`, `S_Z = (π C_Z)^⊥`, `K_X = {u : (0,u) ∈ C_X}`, `K_Z = {u : (0,u) ∈ C_Z}^⊥`.
Then `S_X ⊆ S_Z^⊥`, `K_X ⊆ K_Z^⊥`, and there is a twist `N` (CNOTs from `A` onto `B`) with
`V_N Q = CSS(S_X, S_Z) ⊗ CSS(K_X, K_Z)`; in particular `k = k_S + k_K`. The twist may be changed by
any map sending `S_X` into `K_X` and `S_Z^⊥` into `K_Z^⊥` (and by no other), and `N = 0` works
exactly when `C_X = S_X ⊕ K_X` and `C_Z = S_Z^⊥ ⊕ K_Z^⊥`. -/
theorem lemma_2 {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (Q : CSSCode (σ ⊕ κ)) (hQ : Q.IsValid) :
    let S : CSSCode σ := ⟨Q.SX.map projSeed, perp ((perp Q.SZ).map projSeed)⟩
    let K : CSSCode κ := ⟨Q.SX.comap inrLin, perp ((perp Q.SZ).comap inrLin)⟩
    S.IsValid ∧ K.IsValid ∧
    (∃ N₀ : Matrix κ σ (ZMod 2),
      (codeSpace Q).map (opV N₀).mulVecLin = codeSpace (S.prod K) ∧
      ∀ N : Matrix κ σ (ZMod 2),
        (codeSpace Q).map (opV N).mulVecLin = codeSpace (S.prod K) ↔
          (∀ s ∈ S.SX, (N - N₀) *ᵥ s ∈ K.SX) ∧ (∀ s ∈ perp S.SZ, (N - N₀) *ᵥ s ∈ perp K.SZ)) ∧
    Q.numLogical = S.numLogical + K.numLogical ∧
    ((codeSpace Q).map (opV (0 : Matrix κ σ (ZMod 2))).mulVecLin = codeSpace (S.prod K) ↔
      Q.SX = prodSub S.SX K.SX ∧ perp Q.SZ = prodSub (perp S.SZ) (perp K.SZ)) := by sorry

end DepthOneCSS

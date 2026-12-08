-- Prove2me | Theorems.hex_70.hex_fb.Thm_YardMAC_Degradable_section_3_5_instrument
-- name    : YardMAC.Degradable.section_3_5_instrument
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:44.811509+00:00
-- url     : https://prove2.me/theorems/70fbe43a-daf4-5cd4-b89a-348f4d553dea
-- title:
--   Section 3.5 — the coherent information of an instrument is $\sum_xp(x)I_c(\rho,\mathcal N_x)$
-- statement:
--   Let $S$ be a finite set, $p$ a probability vector on $S$, and for each $x\in S$ let $\mathcal N_x:A'\to B$ be a channel with isometric extension $U_x:A'\to BE_x$. Let $\mathcal N:A'\to SB$, $\mathcal N(\tau)=\sum_xp(x)|x\rangle\langle x|\otimes\mathcal N_x(\tau)$, be the instrument with components $\{p(x)\mathcal N_x\}$, and let $W:A'\to(SB)F$ be any isometric extension of $\mathcal N$. Then for every state $\rho$ on $A'$
--   $$I_c(\rho,\mathcal N)=\sum_xp(x)\,I_c(\rho,\mathcal N_x),$$
--   where $I_c(\rho,\mathcal N)=H(\mathcal N(\rho))-H(\mathcal N^c(\rho))$ is computed with the complement of $W$ and each $I_c(\rho,\mathcal N_x)$ with the complement of $U_x$.
--
--   Differences from the source:
--   - encoding: instrument N : A′ → BX, τ ↦ Σ_x p(x)|x⟩⟨x|_X ⊗ N_x(τ) → classical register first: N : A′ → S × B, instrument p (fun x => isoChannel (U x)); reason: reordering of tensor factors; the label set X is called S to avoid a clash with Lean names
--   - encoding: Ic(ρ, N) and Ic(ρ, N_x) for fixed isometric extensions → an arbitrary isometric extension W of N (any finite environment F) and isometric extensions U x : Matrix (B × E x) A′ ℂ of the N_x; reason: the source notes Ic(ρ, N) does not depend on the extension (p. 46); every channel has one, so quantifying over U x covers all channels N_x
-- source:
--   arXiv:quant-ph/0506050v1, Section 3.5 (coherent information of an instrument), p. 50

import Mathlib
import Definitions.hex_33.hex_84.Def_YardMAC_Degradable_Channels

noncomputable section

namespace YardMAC.Degradable

open QAlgorithms

/-- §3.5 (coherent information of an instrument), p. 50 (PDF 59). Let `N : A′ → SB`,
`N(τ) = ∑ₓ p(x)|x⟩⟨x| ⊗ Nₓ(τ)`, be an instrument (`p` a probability vector on the finite set `S`,
each `Nₓ = Tr_{Eₓ} Uₓ(·)Uₓ†` a channel with isometric extension `Uₓ : A′ → BEₓ`). For every
isometric extension `W : A′ → (SB)F` of `N` and every input state `ρ`:
`I_c(ρ, N) = ∑ₓ p(x) I_c(ρ, Nₓ)`, coherent informations computed from `W` and from the `Uₓ`. -/
theorem section_3_5_instrument {A' S B F : Type*} [Fintype A'] [DecidableEq A'] [Fintype S]
    [DecidableEq S] [Fintype B] [DecidableEq B] [Fintype F] [DecidableEq F]
    {E : S → Type*} [∀ x, Fintype (E x)] [∀ x, DecidableEq (E x)]
    (p : S → ℝ) (hp : IsProbVector p) (U : ∀ x, Matrix (B × E x) A' ℂ)
    (hU : ∀ x, IsIsometry (U x))
    (W : Matrix ((S × B) × F) A' ℂ) (hW : IsIsometry W)
    (hWN : ∀ τ : Matrix A' A' ℂ, isoChannel W τ = instrument p (fun x => isoChannel (U x)) τ)
    (ρ : Matrix A' A' ℂ) (hρ : IsDensityMatrix ρ) :
    chanCoherentInfo W ρ = ∑ x, p x * chanCoherentInfo (U x) ρ := by sorry

end YardMAC.Degradable

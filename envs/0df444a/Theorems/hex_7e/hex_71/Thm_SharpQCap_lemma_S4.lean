-- Prove2me | Theorems.hex_7e.hex_71.Thm_SharpQCap_lemma_S4
-- name    : SharpQCap.lemma_S4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:29.039899+00:00
-- url     : https://prove2.me/theorems/7e7145fe-6b80-551f-872f-23896f589dd3
-- title:
--   Lemma S4 — $\|P_xP_y\|_\infty\le\min\{1,d^{s(x,y)}/M\}$ for two decoder placements
-- statement:
--   In the setting of Appendix S1 ($d=|B|$, $|R|=|\hat S|=M$), let $U_x:B_xG_x\to\hat SE_x$ be unitaries, $x\in\{0,1\}^n$, and $P_x$ the projections of Eq. (S6) on $H_{\mathrm{tot}}$. For all distinct $x,y$,
--   $$\|P_xP_y\|_\infty\le\min\Big\{1,\frac{d^{s(x,y)}}{M}\Big\},\qquad s(x,y)=|\{j:x_j=y_j\}|.$$
--
--   Differences from the source:
--   - generalization: U_x unitary dilations of copies of the decoder of a fixed scheme for an antidegradable N → arbitrary unitaries U_x : B_x ⊗ G_x → Ŝ ⊗ E_x (no channel, state or decoder in the statement); reason: the proof uses only unitarity of U_x, U_y; the paper's dilations are such unitaries, so the Lean statement specializes to the source lemma
--   - encoding: canonical tensor-factor permutations understood throughout → explicit selections b ↦ (j ↦ b j (x j)) and b ↦ (j ↦ b j (¬ x j)) on labels b : Fin n → Bool → B; reason: Lean needs the permutations explicitly; same operators
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Lemma S4, p. 14

import Mathlib
import Definitions.hex_4c.hex_de.Def_SharpQCap_Boolean
import Definitions.hex_a5.hex_61.Def_SharpQCap_Placements

/-!
Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Lemma S4, p. 14:
"For all distinct `x, y ∈ {0,1}ⁿ`, the projections of Eq. (S6) satisfy
`‖P_x P_y‖_∞ ≤ min{1, d^{s(x,y)}/M}`, `d = |B|` (S34)."

The projections of (S6) are built from unitaries `U_x : B_x G_x → Ŝ E_x` (unitary dilations of
copies of the decoder, with ancilla and environment enlarged so that dimensions match). The
statement is made for arbitrary such unitaries: the proof uses only their unitarity.
-/

open Matrix

namespace SharpQCap

/-- **Lemma S4.** Overlap of two decoder placements: `‖P_x P_y‖ ≤ min{1, |B|^{s(x,y)}/M}`. -/
theorem lemma_S4 {B : Type} [Fintype B] [DecidableEq B] (n M : ℕ)
    (G E : (Fin n → Bool) → Type) [∀ x, Fintype (G x)] [∀ x, DecidableEq (G x)]
    [∀ x, Fintype (E x)] [∀ x, DecidableEq (E x)]
    (U : ∀ x, Matrix (Fin M × E x) ((Fin n → B) × G x) ℂ)
    (hU : ∀ x, (U x)ᴴ * U x = 1 ∧ U x * (U x)ᴴ = 1)
    (x y : Fin n → Bool) (hxy : x ≠ y) :
    opNormC (placementProj G E U x * placementProj G E U y) ≤
      min 1 ((Fintype.card B : ℝ) ^ agree x y / M) := by sorry

end SharpQCap

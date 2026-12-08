-- Prove2me | Theorems.hex_6a.hex_3d.Thm_SharpQCap_proposition_9
-- name    : SharpQCap.proposition_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:13:35.972479+00:00
-- url     : https://prove2.me/theorems/6a3d71b2-56b4-5385-bf3b-bcc44e4367a7
-- title:
--   Proposition 9 (flagged bound) — $Q_{\exp}^{(\dagger)}(\mathcal F)\le q\log d_0$
-- statement:
--   Let $\mathcal K_0:A'\to B^{(0)}$ be a channel, $\mathcal K_1:A'\to B^{(1)}$ an antidegradable channel, $d_0=|B^{(0)}|$, and $q,w\ge0$ with $q+w=1$. Then the flagged channel $\mathcal F(\rho)=q\,\mathcal K_0(\rho)\otimes|0\rangle\langle0|_C+w\,\mathcal K_1(\rho)\otimes|1\rangle\langle1|_C$ (outputs in $B^{(0)}\oplus B^{(1)}$) satisfies
--   $$Q_{\exp}^{(\dagger)}(\mathcal F)\le q\log_2d_0.$$
--   The cases $q=0$ and $w=0$ are included.
--
--   Differences from the source:
--   - encoding: B(0), B(1) regarded as subspaces of B(0) ⊕ B(1), embeddings omitted → output (B₀ ⊕ B₁) × Fin 2 with the two embeddings and the flag written out; reason: Lean needs the embeddings explicitly; same channel
--   - encoding: capacities, lim inf and lim sup as extended real numbers → EReal sSup/sInf, lim inf/lim sup of the coerced real sequences; reason: Lean convention; same values, no junk value of a real sup/inf
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Proposition 9, p. 7

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_74.hex_86.Def_SharpQCap_Codes
import Definitions.hex_91.hex_87.Def_SharpQCap_AntidegradableWeight

/-!
Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Proposition 9, p. 7:
"Proposition 9 (Flagged bound). Let `K₀ : A′ → B(0)` be an arbitrary channel, let
`K₁ : A′ → B(1)` be antidegradable, put `d₀ := |B(0)|`, and let `q + w = 1` with `q, w ≥ 0`. Then the
flagged channel `F(ρ) := q K₀(ρ) ⊗ |0⟩⟨0|_C + w K₁(ρ) ⊗ |1⟩⟨1|_C` (43) satisfies
`Q_exp(†)(F) ≤ q log d₀`. If `B(0)` and `B(1)` are different, we regard both as subspaces of
`B(0) ⊕ B(1)` and omit the corresponding embeddings."
-/

namespace SharpQCap

open WildeQIT

/-- **Proposition 9** (flagged bound), including the edge cases `q = 0` and `w = 0`. -/
theorem proposition_9 {A' B₀ B₁ : Type} [Fintype A'] [DecidableEq A'] [Fintype B₀]
    [DecidableEq B₀] [Fintype B₁] [DecidableEq B₁]
    (K₀ : QChannel A' B₀) (K₁ : QChannel A' B₁) (hK₁ : IsAntidegradable K₁)
    (q w : ℝ) (hq : 0 ≤ q) (hw : 0 ≤ w) (hqw : q + w = 1) :
    Qexp (flagged K₀ K₁ q w hq hw hqw) ≤
      ((q * Real.logb 2 (Fintype.card B₀) : ℝ) : EReal) := by sorry

end SharpQCap

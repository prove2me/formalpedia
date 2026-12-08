-- Prove2me | Theorems.hex_b7.hex_44.Thm_GaussFlowTest_lemma_F_11
-- name    : GaussFlowTest.lemma_F_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:45:05.842946+00:00
-- url     : https://prove2.me/theorems/b744393f-8af2-5983-8c69-5926a171f28d
-- title:
--   Lemma F.11 — $I-T_{\mathrm{tet}}\ge\frac49(I-P_{\mathrm{all}})\ge\frac49(I-P_{\mathrm{diff},4})$; hence $R_{G,3}\ge\frac49R_{\mathrm{diff},4}$
-- statement:
--   For every $n$, on four-copy Fock space $I-T_{\mathrm{tet}}\ge\frac49(I-P_{\mathrm{all}})\ge\frac49(I-P_{\mathrm{diff},4})$ (F.66), with $T_{\mathrm{tet}}=\frac14\sum_i\hat P_i$ ($\hat P_i$ the three-copy test on the triple omitting copy $i$) and $P_{\mathrm{all}}$ the average over all rotations of $u^\perp$, $u=(1,1,1,1)/2$; consequently $R_{G,3}(\psi)\ge\frac49R_{\mathrm{diff},4}(\psi)$ for every unit $\psi$ (F.67).
--
--   Differences from the source:
--   - encoding: Fock space $F_n$ and the families $G,G_0,C$ → $\ell^2(\mathrm{Fin}\,n\to\mathbb N)$ and the published `GaussTesting.Gb`, `Gb0`, `Coh` (all phases, no energy bound); reason: same objects
--   - encoding: Haar averages of copy rotations $\Gamma(I_n\otimes O)$ → the projectors onto the vectors unchanged by the rotations, written through Bargmann functions ($F(z)\mapsto F(zO)$); reason: the Haar average of a unitary representation is the projector onto its fixed vectors ((C.10), (F.11)-(F.12)); Bargmann functions determine vectors
--   - encoding: $P_{\mathrm{diff},4}$, conjugated back from $\tilde P$ through the beam splitters → the average of the rotations of the plane spanned by $(1,-1,0,0)/\sqrt2$, $(0,0,1,-1)/\sqrt2$ (`testDiff4`); reason: this is $B^{\dagger\otimes2}\tilde PB^{\otimes2}$ after regrouping
-- source:
--   arXiv:2609.40270v1, Lemma F.11, p. 76

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson

namespace GaussFlowTest

open GaussTesting Asymptotics
/-- **Lemma F.11** (tetrahedral comparison), arXiv:2609.40270v1, p. 76.
On four-copy Fock space `I − T_tet ≥ (4/9)(I − P_all) ≥ (4/9)(I − P_{diff,4})` (F.66) in the Loewner
order; consequently `R_{G,3}(ψ) ≥ (4/9) R_{diff,4}(ψ)` (F.67) for every unit `ψ`. -/
theorem lemma_F_11 (n : ℕ) :
    ((1 - Ttet n) - (4 / 9 : ℂ) • (1 - Pall n)).IsPositive ∧
    ((4 / 9 : ℂ) • (1 - Pall n) - (4 / 9 : ℂ) • (1 - proj (testDiff4 n))).IsPositive ∧
    ∀ ψ : Ell2 (Fin n → ℕ), ‖ψ‖ = 1 → 4 / 9 * Rdiff4 ψ ≤ rejProb (testGq n 3) ψ := by sorry

end GaussFlowTest

-- Prove2me | Theorems.hex_4e.hex_a6.Thm_WinningLimitAverage_icProb_eq_scoreProb
-- name    : WinningLimitAverage.icProb_eq_scoreProb
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:39:06.126656+00:00
-- url     : https://prove2.me/theorems/4ea686e5-12e6-51c1-867a-c33048a4f699
-- title:
--   Impartial culture equals the uniform score model
-- statement:
--   Let $n,m\in\mathbb N$. In the **score model** each voter–candidate pair $(v,a)\in[n]\times[m]$ receives an independent score $s_{v,a}\sim\mathrm{Unif}[0,1]$, and voter $v$ ranks the candidates by decreasing score: $a\succ_{R_v}b\iff s_{v,a}>s_{v,b}$. A profile $\mathcal P=(R_v)_v$ is **compatible** with a score matrix $S=(s_{v,a})$ when, for every voter $v$ and candidates $a,b$,
--   $$a\succ_{R_v} b\iff s_{v,a}>s_{v,b}.$$
--
--   Let $E$ be any event on profiles and $A$ any set of score matrices such that, for every score matrix $S$ whose rows have pairwise distinct entries and every profile $\mathcal P$ compatible with $S$, we have $\mathcal P\in E\iff S\in A$. Then
--   $$\Pr_{\mathcal P\sim\mathrm{IC}(n,m)}[E]\;=\;\Pr_{S\sim\mathrm{Unif}[0,1]^{n\times m}}[A].$$
--
--   This is the equivalence between the impartial culture and the score model that the paper states in §2 and uses in all its proofs: probabilities of events about rankings may be computed with independent uniform scores. Since ties have probability $0$, only score matrices with distinct row entries matter, and for those the compatible profile is unique.
--
--   **Formalization Note** Profiles are position maps (`P v a < P v b` means voter `v` prefers `a` to `b`); $\Pr_{\mathrm{IC}(n,m)}$ is `icProb` (counting over the $(m!)^n$ profiles) and the score probability is `scoreProb`, the real-valued measure of $A$ under `scoreMeasure`. No measurability of $A$ is assumed: $A$ agrees almost surely with a measurable set.
-- source:
--   Lin, Qin, Wang, and Xia, Winning in the Limit: Average-Case Committee Selection with Many Candidates, arXiv:2602.04815v1, §2 'Score' paragraph, printed p. 7, PDF 8 (equivalent generation of IC by i.i.d. Unif[0,1] scores; see also Sauermann arXiv:2203.13713)

import Mathlib
import Definitions.hex_78.hex_b3.Def_WinningLimitAverage_ImpartialCulture
import Definitions.hex_2f.hex_7e.Def_WinningLimitAverage_ScoreModel

namespace WinningLimitAverage

/-- **Score model of the impartial culture** (arXiv:2602.04815v1, §2 "Score", printed p. 7,
PDF 8). Let each of the `n m` scores `s_{v,a}` be independent `Unif[0,1]` and let voter `v` rank
the candidates by decreasing score. If an event `E` on profiles and a set `A` of score matrices
agree whenever every voter's scores are pairwise distinct (`E 𝒫 ↔ s ∈ A` for the unique profile
`𝒫` compatible with `s`), then `Pr_{𝒫 ∼ IC(n,m)}[E] = Pr_{S ∼ Unif[0,1]^{n×m}}[A]`. -/
theorem icProb_eq_scoreProb (n m : ℕ) (E : Profile n m → Prop) (A : Set (ScoreMatrix n m))
    (hA : ∀ s : ScoreMatrix n m, (∀ v, Function.Injective (s v)) →
      ∀ P : Profile n m, (∀ v a b, P v a < P v b ↔ s v b < s v a) → (E P ↔ s ∈ A)) :
    icProb n m E = scoreProb n m A := by sorry

end WinningLimitAverage

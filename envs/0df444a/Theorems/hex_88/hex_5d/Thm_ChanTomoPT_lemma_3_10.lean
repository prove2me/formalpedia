-- Prove2me | Theorems.hex_88.hex_5d.Thm_ChanTomoPT_lemma_3_10
-- name    : ChanTomoPT.lemma_3_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:11.01392+00:00
-- url     : https://prove2.me/theorems/885df41b-5e99-58fe-99af-b57600f07323
-- title:
--   Lemma 3.10 — the local tester T̃ᵢ completes to a parallel tester and simulates dilations (both items)
-- statement:
--   For the operators $\{\widetilde T_i\}$ of Eq. (10): (1) there is $\widetilde T_\perp\ge0$ such that $\{\widetilde T_i\}\cup\{\widetilde T_\perp\}$ is a parallel tester; (2) for every $\mathcal E\in\mathbf{QChan}^r_{d_1,d_2}$, $\widetilde T_i\star C_{\mathcal E}^{\otimes n}=\mathbb E_{W\sim\mathrm{Dilation}^r(\mathcal E)}[T_i\star C_W^{\otimes n}]$.
--
--   Differences from the source:
--   - reading: T̃_⊥ constructed in Eq. (21) → existence of a positive semidefinite T̃_⊥; reason: the page states item 1 existentially
--   - encoding: extra outcome ⊥ → outcome type Option ι with none = ⊥; reason: Lean encoding
--   - reading: Schur–Weyl basis and every dilation V0 defining the Haar law fixed arbitrarily → stated for every Schur–Weyl basis and every dilation V0 defining the Haar law; reason: the page fixes an arbitrary one; the claim holds for each
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 3.10, p. 24

import Mathlib
import Definitions.hex_4d.hex_59.Def_ChanTomoPT_Tester
import Definitions.hex_a1.hex_81.Def_ChanTomoPT_Dilation
import Definitions.hex_6d.hex_4b.Def_ChanTomoPT_localTester

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 3.10** (arXiv:2604.17369v2, Lemma 3.10, p. 24). Let `{Tᵢ}` be a parallel tester with
`n` queries to isometries in `ISO_{d1, r d2}` and `{T̃ᵢ}` the local tester of Eq. (10)
(`localTester`, built with Schur–Weyl bases `SAB`, `SR` in Young's orthogonal basis).

1. There is a positive semidefinite `T̃_⊥` such that `{T̃ᵢ}ᵢ ∪ {T̃_⊥}` is a parallel tester (the
   page constructs it in Eq. (21); the outcome `none` is `⊥`).
2. For every channel `E ∈ QChan^r_{d1,d2}` the tester produces `i` with probability
   `T̃ᵢ ⋆ C_E^{⊗n} = E_{W∼Dilation^r(E)}[Tᵢ ⋆ C_W^{⊗n}]`, for every dilation `V₀` of `E` used to
   define the Haar law on `Dilation^r(E)`.

`r` may exceed `d1 d2` (the proof sets `s = min{d1 d2, r}`). -/
theorem lemma_3_10 {d1 d2 r n : ℕ} {ι : Type} (SAB : SWBasis (Fin d1 × Fin d2) n)
    (SR : SWBasis (Fin r) n) (T : ParTester (Fin d1) (Fin d2 × Fin r) n ι) :
    (∃ Tperp : Matrix (Fin n → Fin d1 × Fin d2) (Fin n → Fin d1 × Fin d2) ℂ,
      Tperp.PosSemidef ∧ IsParTester (fun o : Option ι => o.elim Tperp (localTester SAB SR T.T))) ∧
    ∀ E ∈ QChan r d1 d2, ∀ V0 ∈ Dilation r E, ∀ i,
      outcomeProb (localTester SAB SR T.T) E i =
        dilExp V0 (fun W => outcomeProb T.T (isoChan W) i) := by sorry

end ChanTomoPT

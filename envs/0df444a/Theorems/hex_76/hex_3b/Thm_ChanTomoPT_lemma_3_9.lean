-- Prove2me | Theorems.hex_76.hex_3b.Thm_ChanTomoPT_lemma_3_9
-- name    : ChanTomoPT.lemma_3_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:04.700583+00:00
-- url     : https://prove2.me/theorems/763b81f4-153b-5584-b307-327cae1934be
-- title:
--   Lemma 3.9 — the twirled tester T̄ᵢ is parallel and simulates dilations (both items)
-- statement:
--   Let $\{T_i\}$ be a parallel tester with $n$ queries to $V\in\mathbf{ISO}_{d_1,rd_2}$ and $\overline T_i=\mathbb E_{U\sim\mathbb U_r}[U^{\otimes n}T_iU^{\dagger\otimes n}]$ (Eq. (9)). (1) $\{\overline T_i\}$ is a parallel tester and $\overline T_i\star C_V^{\otimes n}=\mathbb E_{W\sim\mathrm{Dilation}^r(\mathrm{Contract}_r(V))}[T_i\star C_W^{\otimes n}]$ (11). (2) With $s=\min\{d_1d_2,r\}$ and $|V\rangle\!\rangle^{\otimes n}=\bigoplus_{\lambda\vdash_sn}|I_{P_\lambda}\rangle\!\rangle\otimes|V_\lambda\rangle$ (Lemma 3.11), $\overline T_i\star C_V^{\otimes n}=\sum_{\lambda\vdash_sn}\frac1{\dim Q^r_\lambda}\operatorname{tr}\big(\operatorname{tr}_{Q^r_{anc,\lambda}}(\langle\!\langle I_{P_\lambda}|\overline T_i^T|I_{P_\lambda}\rangle\!\rangle)\cdot\operatorname{tr}_{Q^r_{anc,\lambda}}(|V_\lambda\rangle\langle V_\lambda|)\big)$.
--
--   Differences from the source:
--   - reading: |V_λ⟩ appearing in the decomposition of Lemma 3.11 → item 2 for every family V_λ satisfying the decomposition (hypothesis); reason: the page refers to the decomposition; Lemma 3.11 guarantees one exists
--   - encoding: tr(X · Y) of block operators → trace written out in Schur–Weyl coordinates (swBlock and Σ_qr V_λ conj V_λ); reason: coordinate form
--   - reading: Schur–Weyl basis of the AB and ancilla systems fixed arbitrarily → stated for every Schur–Weyl basis of the AB and ancilla systems; reason: the page fixes an arbitrary one; the claim holds for each
--   - encoding: E_{W∼Dilation^r(Contract_r(V))} → dilExp V (Haar average of (U ⊗ I)V); reason: V is a dilation of Contract_r(V)
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 3.9, p. 23

import Mathlib
import Definitions.hex_4d.hex_59.Def_ChanTomoPT_Tester
import Definitions.hex_a1.hex_81.Def_ChanTomoPT_Dilation
import Definitions.hex_6d.hex_4b.Def_ChanTomoPT_localTester

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 3.9** (arXiv:2604.17369v2, Lemma 3.9, pp. 23–24). Let `{Tᵢ}` be a parallel tester with
`n` queries to isometries `V ∈ ISO_{d1, r d2}` (`V : ℂ^{d1} → ℂ^{d2} ⊗ ℂ^r`) and
`T̄ᵢ = E_{U∼U_r}[U^{⊗n} Tᵢ U^{†⊗n}]` (Eq. (9), `twirl`).

1. `{T̄ᵢ}` is a parallel tester, and for every isometry `V` it produces `i` with probability
   `T̄ᵢ ⋆ C_V^{⊗n} = E_{W∼Dilation^r(Contract_r(V))}[Tᵢ ⋆ C_W^{⊗n}]` (11); `V` is a dilation of
   `Contract_r(V)`, so the expectation is the Haar average over `W = (U ⊗ I) V`.
2. With `s = min{d1 d2, r}` and `|V⟩⟩^{⊗n} = ⊕_{λ ⊢_s n} |I_{P_λ}⟩⟩ ⊗ |V_λ⟩` the decomposition of
   Lemma 3.11 (`|V⟩⟩` viewed in `(ℂ^{d1} ⊗ ℂ^{d2}) ⊗ ℂ^r`),
   `T̄ᵢ ⋆ C_V^{⊗n} = ∑_{λ ⊢_s n} (dim Q^r_λ)⁻¹ tr(tr_{Q^r_{anc,λ}}(⟨⟨I_{P_λ}| T̄ᵢᵀ |I_{P_λ}⟩⟩) ·
   tr_{Q^r_{anc,λ}}(|V_λ⟩⟨V_λ|))`.

In item 2 the Schur–Weyl bases `SAB` of `(ℂ^{d1} ⊗ ℂ^{d2})^{⊗n}` and `SR` of `(ℂ^r)^{⊗n}` are
arbitrary (Young's orthogonal basis on the `P_λ`); `Vlam q_{AB} q_r` are the coefficients of
`|V_λ⟩`, given by the decomposition hypothesis. The trace of the product is written out: the
entry `(q, q')` of the first factor is `swBlock`, the entry `(q', q)` of the second is
`∑_{q_r} Vlam q' q_r · conj(Vlam q q_r)`. -/
theorem lemma_3_9 {d1 d2 r n : ℕ} {ι : Type} (T : ParTester (Fin d1) (Fin d2 × Fin r) n ι) :
    (IsParTester (twirl T.T) ∧
      ∀ V : Matrix (Fin d2 × Fin r) (Fin d1) ℂ, IsIsometry V → ∀ i,
        outcomeProb (twirl T.T) (isoChan V) i =
          dilExp V (fun W => outcomeProb T.T (isoChan W) i)) ∧
    ∀ (SAB : SWBasis (Fin d1 × Fin d2) n) (SR : SWBasis (Fin r) n)
      (V : Matrix (Fin d2 × Fin r) (Fin d1) ℂ), IsIsometry V →
      ∀ Vlam : SAB.Q → SR.Q → ℂ,
        (∀ (ca : (q : SAB.Q) × SYT (SAB.lab q)) (cr : (q : SR.Q) × SYT (SR.lab q)),
          swCoeff2 SAB SR (vecPowIso V n) ca cr =
            if SAB.lab ca.1 = SR.lab cr.1 ∧ ca.2.1 = cr.2.1 then Vlam ca.1 cr.1 else 0) →
        ∀ i, outcomeProb (twirl T.T) (isoChan V) i =
          (∑ qa, ∑ qa', if SAB.lab qa = SAB.lab qa' then
            ((1 : ℂ) / (SR.dimQ (SAB.lab qa) : ℂ)) *
              swBlock SAB SR (regroupOp (twirl T.T i)ᵀ) qa qa' *
                ∑ qr, (if SR.lab qr = SAB.lab qa then Vlam qa' qr * star (Vlam qa qr) else 0)
          else 0).re := by sorry

end ChanTomoPT

-- Prove2me | Theorems.hex_91.hex_ec.Thm_GaussRepeaterNoGo_lemma_3
-- name    : GaussRepeaterNoGo.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:45:42.44743+00:00
-- url     : https://prove2.me/theorems/91ec0848-c09c-5cf9-9f3f-a483383672a7
-- title:
--   Lemma 3 — composition with attenuation: $\mathcal A_\lambda$ on $B$ turns a $1/\gamma$-extendable QCM into a $1/(\lambda\gamma)$-extendable one
-- statement:
--   For all $\lambda,\gamma\in[0,1]$ and every QCM $V_{AB}$ on $A|B$: if $V_{AB}$ is $1/\gamma$-extendable, then after the attenuation channel $\mathcal A_\lambda:B\to B$ the QCM $V'_{AB}=(I_A\oplus\sqrt\lambda I_B)V_{AB}(I_A\oplus\sqrt\lambda I_B)+0_A\oplus(1-\lambda)I_B$ is $1/(\lambda\gamma)$-extendable.
--
--   Differences from the source:
--   - encoding: a QCM V_AB that is 1/γ-extendable; the output is 1/(λγ)-extendable → FracExt V γ → FracExt (attenB λ V) (λγ), with γ ∈ [0,1] inside FracExt; no separate QCM hypothesis; reason: Definition 2 depends only on the QCM and FracExt V γ already forces V to be a QCM; the predicate form with parameter γ includes λγ = 0, where 1/(λγ) is undefined
--   - reading: an attenuation channel A_λ : B → B → λ ∈ [0,1], acting on every mode of B by V ↦ (I ⊕ √λI)V(I ⊕ √λI) + 0 ⊕ (1−λ)I; reason: transmissivities lie in [0,1] (p. 1) and the QCM action of A_λ is given on p. 2
-- source:
--   arXiv:2606.05097v2, Lemma 3, p. 3

import Mathlib
import Definitions.hex_2e.hex_8b.Def_GaussRepeaterNoGo_PhaseSpace
import Definitions.hex_4a.hex_09.Def_GaussRepeaterNoGo_FracExt

open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance)

namespace GaussRepeaterNoGo

/-- arXiv:2606.05097v2, Lemma 3 (Composition with attenuation), p. 3: if the QCM `V_AB` is
`1/γ`-extendable, then after the attenuation channel `A_λ : B → B` the QCM
`V'_AB = (I_A ⊕ √λ I_B) V_AB (I_A ⊕ √λ I_B) + 0_A ⊕ (1 − λ) I_B` is `1/(λγ)`-extendable; for
every `λ ∈ [0, 1]` (and every `γ ∈ [0, 1]`, part of `FracExt`). -/
theorem lemma_3 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (V : OscillatorCovariance (A ⊕ B)) (lam γ : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hV : FracExt V γ) :
    FracExt (attenB lam V) (lam * γ) := by sorry

end GaussRepeaterNoGo

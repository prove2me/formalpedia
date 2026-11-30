-- Prove2me | Theorems.hex_d0.hex_53.Thm_IntroDelayAMDP_Aux_A9_attempt_conc
-- name    : IntroDelayAMDP.Aux.A9.attempt_conc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:24:26.930245+00:00
-- url     : https://prove2.me/theorems/d053a4f9-528c-5ccc-b9cf-92f365002bc5
-- title:
--   Concentration of the numbers of attempts for Algorithm 1
-- statement:
--   This is Lemma A.8 (concentration of the numbers of attempts) specialised to the estimates of Algorithm 1, run with the parameters of Appendix A.1 and a large enough universal constant $C$.
--
--   Fix a selection rule for the estimates: for every estimate $(k,s,a)$ an event $E_k(s,a)$ that is determined by the first $k+1$ episodes (that is, when the estimate starts). Write $p_k(s,a)=\gamma+(1-\gamma)\,q^{\pi_k}(s,a)/2$ as in Eq. (27), and let $I_{k,\kappa}(s,a)\in\{0,1\}$ indicate that the attempt of the estimate $(k,s,a)$ in episode $\kappa$ succeeds or randomly stops it. Let $\epsilon_k(s,a)\in[0,\tfrac12]$ be determined when the estimate starts, let $c_{k,\kappa}(s,a)\ge0$ be determined before episode $\kappa$, and let $\lambda>0$, $\delta'\in(0,1)$. Sums below run over the episodes $\kappa<K$ and the estimates $(k,s,a)$ that satisfy $E_k(s,a)$ and are unfinished at the start of episode $\kappa$ (i.e. attempt in episode $\kappa$).
--
--   1. If $(1+(\nu+1)H)\lambda c_{k,\kappa}(s,a)\le\epsilon_k(s,a)p_k(s,a)$ for every such attempt, then with probability at least $1-\delta'$,
--   $$\sum_\kappa\sum_{(k,s,a)}c_{k,\kappa}(s,a)\Bigl(1-\frac{I_{k,\kappa}(s,a)}{(1-\epsilon_k(s,a))p_k(s,a)}\Bigr)\le\frac{\log(1/\delta')}{\lambda}.$$
--   2. If $(1+4(\nu+1)H)\lambda c_{k,\kappa}(s,a)\le\epsilon_k(s,a)p_k(s,a)$ for every such attempt, then with probability at least $1-\delta'$,
--   $$\sum_\kappa\sum_{(k,s,a)}c_{k,\kappa}(s,a)\Bigl(\frac{I_{k,\kappa}(s,a)}{(1+\epsilon_k(s,a))p_k(s,a)}-1\Bigr)\le\frac{\log(1/\delta')}{\lambda}.$$
--
--   It is the form in which the proofs of Lemmas A.9–A.11 replace the numbers of attempts of the estimates by their means.
--
--   **Formalization Note** The paper's cap $\nu H$ on the number of attempting estimates whose acceptance probability is positive is replaced by $(\nu+1)H$, because $\nu$ is real and a pair may hold up to $\lceil\nu\rceil$ unfinished estimates.
-- source:
--   Kulkarni–Nguyen–Chang–Dai, Introducing Feedback Delays to Non-Delayed Adversarial MDPs, STOC 2027 submission #84 (manuscript sha256 a639c54c…5e3530), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/84.pdf, Appendix A.3, pp.34–36: Lemma A.8 applied to Algorithm 1 via Lemma A.6 ("By Lemma A.6, the estimates of Algorithm 1 fit this setting with $i=(k,s,a)$ and $p_i=p_k(s,a)$").

import Mathlib
import Definitions.hex_87.hex_17.Def_IntroDelayAMDP_LayeredSpace
import Definitions.hex_09.hex_c0.Def_IntroDelayAMDP_IsTransition
import Definitions.hex_4a.hex_7e.Def_IntroDelayAMDP_tabParams
import Definitions.hex_ca.hex_a0.Def_IntroDelayAMDP_tapeMeasure
import Definitions.hex_c3.hex_c8.Def_IntroDelayAMDP_tapeFilt
import Definitions.hex_b6.hex_cb.Def_IntroDelayAMDP_runState
import Definitions.hex_a7.hex_7f.Def_IntroDelayAMDP_alg1Policy
import Definitions.hex_c0.hex_03.Def_IntroDelayAMDP_alg1Ind
import Definitions.hex_f0.hex_85.Def_IntroDelayAMDP_occ

namespace IntroDelayAMDP.Aux.A9

open MeasureTheory

open Classical in
/-- Lemma A.8 instantiated for the estimates of Algorithm 1 (restricted to estimates whose start
satisfies an `𝓕_{k+1}`-measurable condition `E`). -/
theorem attempt_conc :
    ∃ C₀ : ℝ, ∀ C ≥ C₀,
      ∀ (St A : Type) [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] (H K : ℕ)
      (L : LayeredSpace St H) (P : St → A → St → ℝ), IsTransition L P →
      ∀ ℓ : ℕ → St → A → ℝ, (∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ < 1 → 1 ≤ K →
      let p := tabParams C 0 (Fintype.card St) (Fintype.card A) H K δ
      let pr : ℕ → St → A → Tape St A K H → ℝ := fun k s a ω =>
        p.gamma + (1 - p.gamma) * occ L P (alg1Policy L P ℓ p ω k) s a / 2
      ∀ (E : ℕ → St → A → Set (Tape St A K H)),
      (∀ k s a, MeasurableSet[tapeFilt St A K H (k + 1)] (E k s a)) →
      ∀ (ε : ℕ → St → A → Tape St A K H → ℝ),
      (∀ k s a, Measurable[tapeFilt St A K H (k + 1)] (ε k s a)) →
      (∀ k s a ω, 0 ≤ ε k s a ω ∧ ε k s a ω ≤ 1 / 2) →
      ∀ (c : ℕ → St → A → ℕ → Tape St A K H → ℝ),
      (∀ k s a κ, k < κ → Measurable[tapeFilt St A K H κ] (c k s a κ)) →
      (∀ k s a κ ω, 0 ≤ c k s a κ ω) →
      ∀ lam δ' : ℝ, 0 < lam → 0 < δ' → δ' < 1 →
      let att : ℕ → St → A → ℕ → Set (Tape St A K H) := fun k s a κ =>
        {ω | ω ∈ E k s a ∧ (runState L P ℓ p ω κ).active k s a}
      let I : ℕ → St → A → ℕ → Tape St A K H → ℝ := fun k s a κ ω =>
        if alg1Ind L P ℓ p ω k κ s a then 1 else 0
      ((∀ k s a κ ω, κ < K → ω ∈ att k s a κ →
          (1 + (p.nu + 1) * H) * lam * c k s a κ ω ≤ ε k s a ω * pr k s a ω) →
        tapeMeasure St A K H {ω | Real.log (1 / δ') / lam <
          ∑ κ ∈ Finset.range K, ∑ k ∈ Finset.range K, ∑ s, ∑ a,
            if ω ∈ att k s a κ then
              c k s a κ ω * (1 - I k s a κ ω / ((1 - ε k s a ω) * pr k s a ω)) else 0}
          ≤ ENNReal.ofReal δ') ∧
      ((∀ k s a κ ω, κ < K → ω ∈ att k s a κ →
          (1 + 4 * (p.nu + 1) * H) * lam * c k s a κ ω ≤ ε k s a ω * pr k s a ω) →
        tapeMeasure St A K H {ω | Real.log (1 / δ') / lam <
          ∑ κ ∈ Finset.range K, ∑ k ∈ Finset.range K, ∑ s, ∑ a,
            if ω ∈ att k s a κ then
              c k s a κ ω * (I k s a κ ω / ((1 + ε k s a ω) * pr k s a ω) - 1) else 0}
          ≤ ENNReal.ofReal δ') := by sorry

end IntroDelayAMDP.Aux.A9

-- Prove2me | Theorems.hex_d0.hex_4f.Thm_SqueezeSense_lemma_24_meas
-- name    : SqueezeSense.lemma_24_meas
-- status  : Open
-- author  : @Senrui Chen
-- created : 2026-12-11T22:07:38.004718+00:00
-- url     : https://prove2.me/theorems/d04f8073-fcce-5804-81ab-792ee43907c9
-- title:
--   Lemma 24 (measurable form) — the simplified access model, with the measurability structure required for Tonelli
-- statement:
--   Lemma 24 of the source turns every Gaussian protocol with squeezing bounded by $z$ and sensing time $S$, sensing the piecewise-constant signal, into a protocol of the *simplified access model*: a full-time tree of depth $n = \lceil S/T \rceil$ whose nodes are rotations of a fixed isotropic Gaussian state of variance $v_z$, whose density is $\prod_i f^{(u_{i-1})}(y_i)$, and whose answer is a function of the transcript. The platform statement of Lemma 24 asserts that the simulated tree is valid at $(S, n)$ and that, for every coefficient sequence $m$ and every reward $g$,
--   $$\mathrm{fInt}\Bigl( l \mapsto \rho_F(m, l)\, g_F(l)\Bigr) \;=\; \mathrm{acc}_G\bigl(m, g, 0\bigr),$$
--   i.e. the density of the simulated transcript, integrated against the reward, reproduces the reward of the Gaussian protocol at every fixed $m$.
--
--   That equality is used in the lower-bound argument after *integrating over the law of the coefficients*: the success probability of the Gaussian protocol is the integral in $m$ of its right-hand side, while the success probability of the simplified-model protocol is the transcript integral of the averaged left-hand side. Passing from one to the other is Fubini–Tonelli, and it requires something the platform statement of Lemma 24 does not provide: the simulated tree must be **measurable**. `GTree.Meas` supplies exactly this for Gaussian protocols (every branch map $y \mapsto \mathrm{acc}$ is measurable), which is why the Gaussian side is well posed; `FTree` carries no analogue, and its branch maps are arbitrary functions.
--
--   This statement is the strengthening that repairs this. Its conclusion conjoins to Lemma 24 three things:
--
--   1. the simulated tree carries `FTree.Meas (v_z) F`, the mirror of `GTree.Meas`: every branch is measurable, the answer map of every branch is measurable in the node outcome, and the transcript density is measurable in the coefficient sequence;
--   2. the density identity of Lemma 24, unchanged;
--   3. the integrated form of that identity, i.e. the Fubini–Tonelli exchange:
--   $$\mathrm{fInt}\Bigl( l \mapsto \Bigl(\int^{\ast} \rho_F(m,l)\, d\mu_q(m)\Bigr) g_F(l)\Bigr) \;=\; \int^{\ast} \mathrm{fInt}\bigl( l \mapsto \rho_F(m,l)\, g_F(l)\bigr)\, d\mu_q(m),$$
--   for every block law $q$ on the $T$ coefficient bins ($\mu_q$ is the corresponding i.i.d.-block law on coefficient sequences).
--
--   Mathematically this is strictly stronger than the platform's Lemma 24 and it is what the paper's argument actually uses: in the source the measurability is implicit in the fact that the simulation is built from the measurable protocol $G$; the formalisation of Lemma 24 lost it, which makes the reduction of Theorems 39 and 49 not derivable from the platform statements alone (the missing measurability is equivalent to every subset of the unit square being Lebesgue measurable, as proved in the project notes). With this statement, Theorems 39 and 49 follow — see `p2o-v1` discussions.
--
--   Formalization note: `F.dens`, `F.ansVal`, `fInt`, `blockSignal`, `GTree.acc`, `IsGaussProtocol`, `vz` are the notions of `Definitions.Def_SqueezeSense_Simplified`, `_Signal` and `_GaussProtocol`; `FTree.Meas` and the measurable structure on `List TOut` are supplied by `Definitions.Def_SqueezeSense_Meas`, which this statement imports. The `TTout`/`FOut` transcript alphabets are `E2 ⊕ List E2` and `E2 ⊕ List TOut`.
-- source:
--   arXiv:2609.38678v1, Appendix H, Lemma 24, combined with the Fubini–Tonelli step used in the proof of the sensing-time lower bounds (Theorems 39 and 49); the measurability is that of Definition 11 (`GTree.Meas`) transported to the simulated tree

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified
import Definitions.hex_28.hex_97.Def_SqueezeSense_Meas

open MeasureTheory ProbabilityTheory Filter Topology

namespace SqueezeSense

/-- Lemma 24 in the measurable form: the simulated simplified-model protocol carries the
measurability structure `FTree.Meas` of the Gaussian protocol it simulates, hence its density
identity can be integrated over the law of the signal coefficients. -/
theorem lemma_24_meas (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) {α : Type} (S : ℝ) (G : GTree α)
    (hG : IsGaussProtocol z S stepSig G) :
    ∃ F : FTree T α, F.Valid S ⌈S / T⌉₊ 0 ∧ FTree.Meas (vz z) F ∧
      (∀ (m : ℕ → ℝ) (g : α → ENNReal),
        fInt (fun l => ENNReal.ofReal (F.dens (vz z) m 0 l) * F.ansVal g l) = G.acc (stepSig m) g 0) ∧
      (∀ (q : ProbabilityMeasure (Fin T → ℝ)) (g : α → ENNReal),
        fInt (fun l => (∫⁻ m, ENNReal.ofReal (F.dens (vz z) m 0 l) ∂(blockSignal T q)) * F.ansVal g l)
          = ∫⁻ m, fInt (fun l => ENNReal.ofReal (F.dens (vz z) m 0 l) * F.ansVal g l) ∂(blockSignal T q)) := by sorry

end SqueezeSense

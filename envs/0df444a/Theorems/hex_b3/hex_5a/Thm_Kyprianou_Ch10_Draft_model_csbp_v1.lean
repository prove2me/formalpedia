-- Prove2me | Theorems.hex_b3.hex_5a.Thm_Kyprianou_Ch10_Draft_model_csbp_v1
-- name    : Kyprianou.Ch10.Draft.model_csbp_v1
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-09T12:52:56.894942+00:00
-- url     : https://prove2.me/theorems/b35a3a7d-8413-5dd6-b54c-dd7552344736
-- title:
--   The forward-Lamperti CSBP carrier of Kyprianou (2006), Chapter 10
-- statement:
--   The forward-Lamperti CSBP carrier of Kyprianou (2006), Chapter 10.
--
--   WHAT THIS CARD IS. It states the forward package of Theorem 10.2 in this campaign's own interface: a Levy driver X, an externally killing clock kill, and a mechanism T, together with the four standard hypotheses (Levy law, independence of the killing clock, the killed Laplace exponent, exponential killing), produce a CSBP Y with branching, path Markov, cadlag paths, an identified mechanism for T, the laws of Y agreeing with the laws of X, and the paths of Y equal to the forward Lamperti path of X under kill.
--
--   WHERE IT COMES FROM. The content is the Proved donor Kyprianou.Ch10.LampertiRepair.theorem_10_2_measurable_killing_v2 (7ae1be5d-32bd-56fd-8037-a3cf9b691b27), applied at its first conjunct. The donor is built on the SAME definition module this campaign uses, Definitions.Def_Kyprianou_Ch10_Core04, so there is no interface bridging: the transplant is free. No new mathematics is involved.
--
--   WHAT DOES NOT TRANSPLANT. The hypothesis Measurable kill is a hypothesis, not a theorem. The published model excludes the Vitali alternative of Theorem 10.2 by ASSUMING the killing clock is measurable; it does not exhibit a Vitali set. This card is therefore a forward carrier only: it cannot refute any unconditional statement, and it cannot discharge the faithful Theorem 10.2, which asks for the forward direction without that hypothesis. Every card built on this one carries that asymmetry in its own natural-language statement.
--
--   The reverse direction is not claimed here: the donor's second conjunct, the reverse Lamperti construction on an enlarged measurable space, is left to the cards that need it.
-- source:
--   Kyprianou (2006), Chapter 10; round thirty-one guarded Lemma 10.14 with the pinned filtrations and the almost-sure right-continuity under the tilted law

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Draft.model_csbp_v1 :
    ∀ (Ω : Type) [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
      (kill : Ω → Mass) (T : Mechanism.Parameters),
      Measurable kill →
      Levy.HasLevyLaw X →
      IndependentKilling X kill →
      HasKilledLaplaceExponent X kill T →
      (∀ x : Time, 0 < x →
        Killing.HasExponentialKilling (X.law (x : ℝ)) kill T.killing) →
      (∃ Y : CSBPRaw Ω,
        HasBranching Y ∧ HasPathMarkov Y ∧ HasCadlagPaths Y ∧
        HasIdentifiedMechanism Y T ∧
        (∀ x : Time, 0 < x → Y.law x = X.law (x : ℝ)) ∧
        (∀ x : Time, 0 < x →
          (∀ᵐ ω ∂ X.law (x : ℝ),
            ∀ t : Time, Y.process t ω = lampertiForward X kill ω t))) := by
  sorry

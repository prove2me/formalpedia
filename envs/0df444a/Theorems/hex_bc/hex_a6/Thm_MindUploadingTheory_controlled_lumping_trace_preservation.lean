-- Prove2me | Theorems.hex_bc.hex_a6.Thm_MindUploadingTheory_controlled_lumping_trace_preservation
-- name    : MindUploadingTheory.controlled_lumping_trace_preservation
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:52:23.896216+00:00
-- url     : https://prove2.me/theorems/bca6b918-7632-581c-85d8-f83f2a2b12d8
-- title:
--   The quotient preserves every finite observation word under shared history policies
-- statement:
--   Given stochastic original and quotient kernels whose block probabilities agree, every initial probability law and every randomized input policy depending only on the common observation history induce equal probabilities for every finite observation word. The original readout is the retained-state readout composed with the retained-state map; the quotient initial law is the pushforward.
-- source:
--   https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/blob/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book/chapters/01-foundations.md, §K05; https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/blob/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book/chapters/02-mathematics-information-learning.md, §A01-L1; https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/blob/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book/chapters/03-physics-biology-neuroscience.md, §B13-L2. These are the exact controlled finite-model source statements. Related background only: https://arxiv.org/html/0710.1986v2, §2, Theorem 1 and equation (1).

import Definitions.hex_25.hex_38.Def_MUT_ControlledLumping
open scoped BigOperators

namespace MindUploadingTheory
theorem controlled_lumping_trace_preservation
    {S A W Y : Type} [Fintype S] [Fintype A] [Fintype W]
    [DecidableEq W] [DecidableEq Y]
    (P : A → S → S → ℝ) (Q : A → W → W → ℝ)
    (ω : S → W) (readout : W → Y)
    (hP : controlledKernel P) (hQ : controlledKernel Q)
    (hblock : ∀ a s w, Q a (ω s) w = blockMass P ω a s w)
    (μ : S → ℝ) (hμ : IsFiniteLaw μ)
    (π : List Y → A → ℝ) (hπ : ∀ history, IsFiniteLaw (π history)) :
    ∀ ys : List Y,
      observedTraceLaw P (readout ∘ ω) μ π ys =
      observedTraceLaw Q readout (lumpedInitial ω μ) π ys := by sorry
end MindUploadingTheory

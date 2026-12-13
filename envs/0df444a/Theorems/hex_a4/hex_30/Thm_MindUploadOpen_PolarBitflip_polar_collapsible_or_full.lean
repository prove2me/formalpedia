-- Prove2me | Theorems.hex_a4.hex_30.Thm_MindUploadOpen_PolarBitflip_polar_collapsible_or_full
-- name    : MindUploadOpen.PolarBitflip.polar_collapsible_or_full
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:48:10.099864+00:00
-- url     : https://prove2.me/theorems/a43031f4-e9c1-5d86-b49e-33a46a651c89
-- title:
--   Known result 7.5: collapse of a shellable polar complex or the full code
-- statement:
--   If the polar complex is shellable, then either the code contains all subsets, or the polar complex can be collapsed to the void complex by finitely many free-face removals. The polar complex of the empty code is void, and a collapse of length 0 is allowed.
-- source:
--   Vladimir Itskov, Alex Kunin, and Zvi Rosen, Hyperplane Neural Codes and the Polar Complex, arXiv:1801.02304v3 (4 February 2019), https://arxiv.org/html/1801.02304v3 ; published in Topological Data Analysis, Abel Symposia 15 (2020), pp.343-369, https://vitskov.github.io/homepage/papers/HyperplaneNeuralCodesandthePolarComplexpdf.pdf . Lemma 7.5, with the void/irrelevant complex convention in Definition 3.1. Full code means all 2^n codewords, not merely the full-support codeword.

import Definitions.hex_1d.hex_d3.Def_MOP_PolarBitflip

open MindUploadOpen.ConvexCodes
open MindUploadOpen.PolarBitflip

theorem MindUploadOpen.PolarBitflip.polar_collapsible_or_full
    (n : ℕ) (C : Code n) (hC : PolarShellable C) :
    C = Set.univ ∨ MindUploadOpen.AlexanderUnion.Collapsible (polarComplex C) := by
  sorry

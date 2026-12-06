-- Prove2me | Theorems.hex_67.hex_12.Thm_GlobalTheory_CompanionTheory_SiegelFrameDet_mul_fromRows_apply
-- name    : GlobalTheory.CompanionTheory.SiegelFrameDet.mul_fromRows_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:47:08.741696+00:00
-- url     : https://prove2.me/theorems/67120dad-03c9-5d4c-9d59-65c03f72edb3
-- title:
--   Siegel Frame Det: mul from Rows apply
-- statement:
--   The Siegel Frame Det construction uses the mul from Rows apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockDetParabolicFrame.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockDetParabolicFrame.lean#L14-L18

import Mathlib
import Definitions.hex_b0.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFrameEquivSymm
import Definitions.hex_42.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockDeterminantLaw
import Definitions.hex_5a.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviDecompOfBlockDet
import Definitions.hex_2f.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockDetParabolicFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.RgEis GlobalTheory.CompanionTheory.SiegelFrame
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelFrameDet

theorem GlobalTheory.CompanionTheory.SiegelFrameDet.mul_fromRows_apply {R : Type} [CommRing R] {β : Type} [Fintype β] [DecidableEq β]
    (M : Matrix (β ⊕ β) (β ⊕ β) R) (C : Matrix (β ⊕ β) β R) (hC : C = Matrix.fromRows (1 : Matrix β β R) 0)
    (i : β ⊕ β) (j : β) : (M * C : Matrix (β ⊕ β) β R) i j = M i (Sum.inl j) := by sorry

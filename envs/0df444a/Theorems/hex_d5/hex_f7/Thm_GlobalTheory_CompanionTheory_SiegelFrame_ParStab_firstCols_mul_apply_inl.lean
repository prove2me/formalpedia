-- Prove2me | Theorems.hex_d5.hex_f7.Thm_GlobalTheory_CompanionTheory_SiegelFrame_ParStab_firstCols_mul_apply_inl
-- name    : GlobalTheory.CompanionTheory.SiegelFrame.ParStab.firstCols_mul_apply_inl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:15:13.225516+00:00
-- url     : https://prove2.me/theorems/d5f7303c-c07e-5068-b20b-7937ffe93fd3
-- title:
--   Par Stab: first Cols mul apply inl
-- statement:
--   The Par Stab construction uses the first Cols mul apply inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicIffFrameParabolic.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicIffFrameParabolic.lean#L20-L21

import Definitions.hex_b0.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFrameEquivSymm
import Definitions.hex_b1.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicIffFrameParabolic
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelFrame GlobalTheory.CompanionTheory.SiegelFrame.ParStab
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.SiegelFrame.ParStab.firstCols_mul_apply_inl (m : Matrix ι ι R) (i j : ι) : (firstCols R ι * m) (Sum.inl i) j = m i j := by sorry

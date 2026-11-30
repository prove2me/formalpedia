-- Prove2me | Theorems.hex_6b.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_Crv_DegFormula_finite_det
-- name    : GlobalTheory.CompanionTheory.Ar.Crv.DegFormula.finite_det
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:22:23.122218+00:00
-- url     : https://prove2.me/theorems/6b132fa3-56a2-5855-a559-b40ba5213399
-- title:
--   Deg Formula: finite det
-- statement:
--   The Deg Formula construction uses the finite det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/BundleDegreeEqSumValuations.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/BundleDegreeEqSumValuations.lean#L9-L18

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_df.hex_06.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.DegFormula

theorem GlobalTheory.CompanionTheory.Ar.Crv.DegFormula.finite_det {K : Type} [Field K] (C : ACurve K) {V : Type} [AddCommGroup V] [Module K V]
    {L : C.I → AddSubgroup V} (b₀ : Module.Basis (Fin (Module.finrank K V)) K V)
    (b : C.I → Module.Basis (Fin (Module.finrank K V)) K V) (hL : IsBun C L)
    (h : ∀ i, IsLatOf C i (b i) (L i)) : {i | C.v i (b₀.det (b i)) ≠ 1}.Finite := by sorry

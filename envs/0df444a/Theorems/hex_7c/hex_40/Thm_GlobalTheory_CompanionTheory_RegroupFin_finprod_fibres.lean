-- Prove2me | Theorems.hex_7c.hex_40.Thm_GlobalTheory_CompanionTheory_RegroupFin_finprod_fibres
-- name    : GlobalTheory.CompanionTheory.RegroupFin.finprod_fibres
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:41:25.822499+00:00
-- url     : https://prove2.me/theorems/7c404e20-2254-58b7-944b-86d836ecb0d3
-- title:
--   Regroup Fin: finprod fibres
-- statement:
--   The Regroup Fin construction uses the finprod fibres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/G8FiniteAuxiliaryStatement.lean#L56-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/G8FiniteAuxiliaryStatement.lean#L56-L83

import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_3e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteConjugacyExists
import Definitions.hex_ce.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_G8FiniteAuxiliaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RegroupFin
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem GlobalTheory.CompanionTheory.RegroupFin.finprod_fibres {X Y : Type} (u : X → Y) (S : Set X) (hu : Set.InjOn u S) (F : X → ℂ) :
    ∏ᶠ w ∈ S, F w = ∏ᶠ v : Y, ∏ᶠ (w : {w : X // u w = v}) (_ : w.1 ∈ S), F w.1 := by sorry

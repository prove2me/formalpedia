-- Prove2me | Theorems.hex_6e.hex_64.Thm_GlobalTheory_CompanionTheory_HermPoisson_J_eq_Jt
-- name    : GlobalTheory.CompanionTheory.HermPoisson.J_eq_Jt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:22:57.801182+00:00
-- url     : https://prove2.me/theorems/6e6402ca-3691-51e9-a27f-473cc61eb891
-- title:
--   Herm Poisson: J eq Jt
-- statement:
--   The Herm Poisson construction uses the J eq Jt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OfHermEBijective.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OfHermEBijective.lean#L40-L41

import Mathlib
import Definitions.hex_46.hex_29.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_BigCellDefs
import Definitions.hex_14.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfHermEBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HermPoisson
variable {D : D7} {r : ℕ}

theorem GlobalTheory.CompanionTheory.HermPoisson.J_eq_Jt (ψ : AddChar (AF D.host.F) ℂ) (V : HSp D) (μ : Measure (Mx D V.rank r)) (φ : Mx D V.rank r → ℂ)
    (β : HermE D r) : J ψ V μ φ β = Jt ψ V μ φ (ofHermE β).1 := by sorry

-- Prove2me | Theorems.hex_ba.hex_31.Thm_GlobalTheory_CompanionTheory_WhitFree_CoefLim_continuous_linear
-- name    : GlobalTheory.CompanionTheory.WhitFree.CoefLim.continuous_linear
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:50:46.93166+00:00
-- url     : https://prove2.me/theorems/ba31840f-cd43-50db-aed5-e1f1d84df147
-- title:
--   Coef Lim: continuous linear
-- statement:
--   The Coef Lim construction uses the continuous linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelWeilStabilizerIntegrable.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelWeilStabilizerIntegrable.lean#L31-L33

import Mathlib
import Definitions.hex_f5.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramNear
import Definitions.hex_eb.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MeasurableSetIntF
import Definitions.hex_c1.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilStabilizerIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open NumberField IsDedekindDomain
open scoped HeckeCharacterZeroLocus.SiegelWeilU
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WhitFree.CoefLim
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  [TopologicalSpace R] [IsTopologicalRing R]

theorem GlobalTheory.CompanionTheory.WhitFree.CoefLim.continuous_linear (L : (R ⊗[F] E) →ₗ[R] R) : Continuous L := by sorry

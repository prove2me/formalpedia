-- Prove2me | Theorems.hex_a2.hex_8b.Thm_GlobalTheory_CompanionTheory_PureTwist_matV_mul_eq_one
-- name    : GlobalTheory.CompanionTheory.PureTwist.matV_mul_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T07:00:25.724653+00:00
-- url     : https://prove2.me/theorems/a28bd5bd-f70d-50d4-b77c-f259c41c8dc0
-- title:
--   Pure Twist: mat V mul eq one
-- statement:
--   The Pure Twist construction uses the mat V mul eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EventuallyMulClosed.lean#L130-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EventuallyMulClosed.lean#L130-L134

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_8e.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyMulClosed
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.MM
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PureTwist
open IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {d : ℕ}

theorem GlobalTheory.CompanionTheory.PureTwist.matV_mul_eq_one {n : ℕ} (v : HeightOneSpectrum (NumberField.RingOfIntegers F))
    {h h' : Matrix (Fin n) (Fin n) (HeckeCharacterZeroLocus.SiegelWeilU.AF F ⊗[F] E)} (e : h * h' = 1) :
    PositivityTheory.SiegelWeilFormula.Gen.matV (E := E) v h * PositivityTheory.SiegelWeilFormula.Gen.matV v h' = 1 := by sorry

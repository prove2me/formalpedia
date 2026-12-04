-- Prove2me | Theorems.hex_52.hex_5f.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_Compare_summable_comp_of_injective_prod
-- name    : GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.Compare.summable_comp_of_injective_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:55:34.456341+00:00
-- url     : https://prove2.me/theorems/525f9222-947e-5390-8476-8eb685bc3a47
-- title:
--   Compare: summable comp of injective prod
-- statement:
--   The Compare construction uses the summable comp of injective prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummablePeriodicBoundByDenominator.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummablePeriodicBoundByDenominator.lean#L20-L26

import Mathlib
import Definitions.hex_fa.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaPartD
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_d6.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermInf
import Definitions.hex_7a.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermOf
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_4a.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummablePeriodicBoundByDenominator
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Hua
open NumberField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.Compare

theorem GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.Compare.summable_comp_of_injective_prod {X Y Q : Type*} [Finite Q] {d : Y → ℝ}
    (hd : ∀ y, 0 ≤ d y) (hs : Summable d) (y : X → Y) (q : X → Q)
    (hinj : Function.Injective fun x => (y x, q x)) : Summable fun x => d (y x) := by sorry

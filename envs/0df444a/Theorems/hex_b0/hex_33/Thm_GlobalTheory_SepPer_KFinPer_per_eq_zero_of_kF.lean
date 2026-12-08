-- Prove2me | Theorems.hex_b0.hex_33.Thm_GlobalTheory_SepPer_KFinPer_per_eq_zero_of_kF
-- name    : GlobalTheory.SepPer.KFinPer.per_eq_zero_of_kF
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:25:39.830791+00:00
-- url     : https://prove2.me/theorems/b03303c9-545e-5bca-9b1f-f227bbbbe501
-- title:
--   KFin Per: per eq zero of k F
-- statement:
--   The KFin Per construction uses the per eq zero of k F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PeriodEqZeroOfVanishingOnKFiniteValues.lean#L94-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PeriodEqZeroOfVanishingOnKFiniteValues.lean#L94-L148

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_01.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CuspFormMapValuesCompactSobolevBound
import Definitions.hex_0c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TprodEqZeroOfKFinOff
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MultTApplyRapidDec
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_59.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PeriodEqZeroOfVanishingOnKFiniteValues
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SepPer GlobalTheory.SepPer.KFinPer
open Formalism.MainNotions.S
open scoped Classical
variable {D : D7}

theorem GlobalTheory.SepPer.KFinPer.per_eq_zero_of_kF : GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.HarishChandraModules → ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (J : Set (GA D V)) (χ : GA D V → ℂ), ∀ y ∈ MultT θ M J χ, ∀ (X : Type) [MeasurableSpace X] (ν : Measure X) (e : X → GA D V) (u : X → ℂ), Measurable e → Integrable u ν → (∀ a ∈ KF M, ∫ x, y a (e x) * u x ∂ν = 0) → ∀ a, ∫ x, y a (e x) * u x ∂ν = 0 := by sorry

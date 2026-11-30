-- Prove2me | Theorems.hex_c7.hex_a0.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BesselData_PosDatum_period_sym
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BesselData.PosDatum.period_sym
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:39:27.407808+00:00
-- url     : https://prove2.me/theorems/c7a0e6f1-7578-5bd8-bc1a-b59e52325f27
-- title:
--   Pos Datum: period sym
-- statement:
--   The Pos Datum construction uses the period sym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/BesselDatum.lean#L137-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/BesselDatum.lean#L137-L138

import Mathlib
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_10.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_BesselDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BesselData
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData.PosDatum
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}

theorem GlobalTheory.IndefiniteRowSideFullHecke.BesselData.PosDatum.period_sym (d : BesselDatum A B ι) (ψ μ 𝓕 ν 𝓝 s φ F) :
    (sym d).period ψ μ 𝓕 ν 𝓝 s φ F = d.period ψ μ 𝓕 ν 𝓝 s φ F := by sorry

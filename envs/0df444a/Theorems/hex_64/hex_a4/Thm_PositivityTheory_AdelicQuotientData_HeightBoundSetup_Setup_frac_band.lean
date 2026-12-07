-- Prove2me | Theorems.hex_64.hex_a4.Thm_PositivityTheory_AdelicQuotientData_HeightBoundSetup_Setup_frac_band
-- name    : PositivityTheory.AdelicQuotientData.HeightBoundSetup.Setup.frac_band
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:25:43.255367+00:00
-- url     : https://prove2.me/theorems/64a44afb-a822-584c-acf9-93549dc2cba9
-- title:
--   Setup: frac band
-- statement:
--   The Setup construction uses the frac band property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/HeightBoundSetup.lean#L176-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/HeightBoundSetup.lean#L176-L199

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_e8.hex_99.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_HeightBoundSetup
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.HeightBoundSetup
variable {G Γ : Type*} [MeasurableSpace G]
variable {ν : Measure G} {D : G → ℝ} {H : G → ℂ} {T : ℝ → G → G} {r : Γ → G → G} {c C : ℝ}
open PositivityTheory.AdelicQuotientData.HeightBoundSetup.Setup
variable (S : Setup ν D H T r c C)
include S

theorem PositivityTheory.AdelicQuotientData.HeightBoundSetup.Setup.frac_band {Hh : G → ℂ} (hm : Measurable Hh) (hT : ∀ t g, Hh (T t g) = Hh g)
    (hr : ∀ γ g, Hh (r γ g) = Hh g) {K : ℝ} (hK : ∀ g, ‖Hh g‖ ≤ K) (n : ℕ) (hn : 0 < n) :
    ∫ g in bnd D 1 (Real.exp c), Hh g ∂ν = n * ∫ g in bnd D 1 (Real.exp (c * (1 / n))), Hh g ∂ν := by sorry

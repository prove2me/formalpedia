-- Prove2me | Theorems.hex_8d.hex_23.Thm_GlobalTheory_JetsOne_last_avg
-- name    : GlobalTheory.JetsOne.last_avg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T01:09:44.746696+00:00
-- url     : https://prove2.me/theorems/8d23f3eb-9287-5cb7-953a-8991618146df
-- title:
--   Jets One: last avg
-- statement:
--   The Jets One construction uses the last avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/JetsGlue.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/JetsGlue.lean#L50-L57

import Mathlib
import Definitions.hex_55.hex_03.Def_Development_AutomorphicArithmetic_LocalEmbeddings_JetsChain
import Definitions.hex_d3.hex_72.Def_Development_AutomorphicArithmetic_LocalEmbeddings_JetsGlue
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.DefStep
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsOpenCompactLevel IsDefiniteSpace)
open scoped ComplexOrder Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.JetsOne
variable {D : D7}
variable {A A' : HSp D} {M M' : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  (ρ : GA D A →* Module.End ℂ M) (Λ : Module.Dual ℂ M) (ρ' : GA D A' →* Module.End ℂ M') (Λ' : Module.Dual ℂ M')
  (s : GA D A' →* GA D A) (e : GfC A' → GfC A) (B : M →ₗ[ℂ] M' →ₗ[ℂ] ℂ)
variable {ρ Λ ρ' Λ' s e B} (h : LastOK ρ Λ ρ' Λ' s e B) {F : GA D A → ℂ} {F' : GA D A' → ℂ} {v : GfC A → M} {v' : GfC A' → M'}
  (hF : IsFinReal ρ F Λ v) (hF' : IsFinReal ρ' F' Λ' v')
include h hF hF'

theorem GlobalTheory.JetsOne.last_avg (κ : Measure (GinfC A')) (h1 : κ.IsHaarMeasure) (h2 : IsProbabilityMeasure κ) (z : GfC A') :
    ∫ k, F (s (z * k)) * F' (z * k) ∂κ = B (v (e z)) (v' z) := by sorry

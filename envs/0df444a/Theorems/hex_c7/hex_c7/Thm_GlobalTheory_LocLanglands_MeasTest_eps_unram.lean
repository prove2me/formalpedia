-- Prove2me | Theorems.hex_c7.hex_c7.Thm_GlobalTheory_LocLanglands_MeasTest_eps_unram
-- name    : GlobalTheory.LocLanglands.MeasTest.eps_unram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:28:58.97286+00:00
-- url     : https://prove2.me/theorems/c7c7e662-18fe-5eea-b599-e4d6daf9eb86
-- title:
--   Meas Test: eps unram
-- statement:
--   The Meas Test construction uses the eps unram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/PowFamIsDeligneMeas.lean#L61-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/PowFamIsDeligneMeas.lean#L61-L67

import Mathlib
import Definitions.hex_b4.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DeligneLocalConstants_6164282d955fb84b
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
import Definitions.hex_17.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLocalLanglands
import Definitions.hex_02.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PowFamIsDeligneMeas_ee55ad628f123fc7
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.MeasTest
variable {Ω : Type} [Field Ω] {A : ValuationSubring Ω}

theorem GlobalTheory.LocLanglands.MeasTest.eps_unram {ε : EpsMeasFamily A} (hε : IsDeligneMeas ε) {L : Type} [Field L] [NumberField L] [Algebra L Ω]
    [IsAlgClosure L Ω] {v : HeightOneSpectrum (𝓞 L)} {h : IsPlaceOver A v} {ψ : AddChar (v.adicCompletion L) Circle}
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) {t : ℝ} (ht : 0 < t) {a : Weil h →* (v.adicCompletion L)ˣ} (ha : IsLocalArtin h a)
    {c : (v.adicCompletion L)ˣ} (hc : HasConductor ψ c) {χ : (v.adicCompletion L)ˣ →* ℂˣ} (hχ : IsUnram χ) :
    (ε L v h ψ t (WD.lpOfChar h (χ.comp a) (ha.smooth (isSmoothChar_of_isUnram hχ))) : ℂ) =
      ((t * nabs _ c : ℝ) : ℂ) * ((χ c)⁻¹ : ℂˣ) := by sorry

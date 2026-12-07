-- Prove2me | Theorems.hex_5c.hex_ac.Thm_GlobalTheory_CompanionTheory_SW_SDOne_selfDual_std
-- name    : GlobalTheory.CompanionTheory.SW.SDOne.selfDual_std
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:24.344566+00:00
-- url     : https://prove2.me/theorems/5cac1e5c-3cd5-5628-ba06-c2e6116e0664
-- title:
--   SDOne: self Dual std
-- statement:
--   The SDOne construction uses the self Dual std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/SelfDualStandardMeasures.lean#L41-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/SelfDualStandardMeasures.lean#L41-L56

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_15.hex_d2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalFieldSelfdualMeasureExistsStatement
import Definitions.hex_b1.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DiscriminantDifferentProductFormulaStatement
import Definitions.hex_6f.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ArchimedeanSelfdualMeasureDiscriminantScaledStatement
import Definitions.hex_a4.hex_ad.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SelfDualStandardMeasures
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.SDOne
open GroundTheory.Global GroundTheory.LocalField
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.SW.SDOne.selfDual_std : ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → ∀ (laminf : Measure (Ainf F)) (lam : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fv F v)), IsStdInf laminf → (∀ v, IsStdV v (lam v)) → ∃ ψ, IsCharAF F ψ ∧ ∃ (cinf : ℝ≥0) (c : HeightOneSpectrum (𝓞 F) → ℝ≥0), IsUnitProd cinf c ∧ (SelfDual (cinf • laminf) (fun s t => psiInf F ψ (s * t))) ∧ ∀ v : HeightOneSpectrum (𝓞 F), (SelfDual (c v • lam v) (fun s t => psiV F ψ v (s * t))) := by sorry

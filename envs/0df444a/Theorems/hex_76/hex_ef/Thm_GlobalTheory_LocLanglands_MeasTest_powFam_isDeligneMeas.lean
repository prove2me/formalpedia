-- Prove2me | Theorems.hex_76.hex_ef.Thm_GlobalTheory_LocLanglands_MeasTest_powFam_isDeligneMeas
-- name    : GlobalTheory.LocLanglands.MeasTest.powFam_isDeligneMeas
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:28:44.410278+00:00
-- url     : https://prove2.me/theorems/76eff344-86ba-58fa-83e8-ea3eef3d4f6e
-- title:
--   Meas Test: pow Fam is Deligne Meas
-- statement:
--   The Meas Test construction uses the pow Fam is Deligne Meas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/PowFamIsDeligneMeas.lean#L78-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/PowFamIsDeligneMeas.lean#L78-L97

import Mathlib
import Definitions.hex_b4.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DeligneLocalConstants_6164282d955fb84b
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
import Definitions.hex_17.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLocalLanglands
import Definitions.hex_02.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PowFamIsDeligneMeas_ee55ad628f123fc7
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
open NumberField IsDedekindDomain ValuativeRel
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.MeasTest
variable {Ω : Type} [Field Ω] {A : ValuationSubring Ω}

theorem GlobalTheory.LocLanglands.MeasTest.powFam_isDeligneMeas
    (H : ∀ (L : Type) [Field L] [NumberField L] [Algebra L Ω] [IsAlgClosure L Ω] (v : HeightOneSpectrum (𝓞 L))
      (h : IsPlaceOver A v) (a : Weil h →* (v.adicCompletion L)ˣ), ¬ IsLocalArtin h a) :
    IsDeligneMeas (powFam (A := A)) := by sorry

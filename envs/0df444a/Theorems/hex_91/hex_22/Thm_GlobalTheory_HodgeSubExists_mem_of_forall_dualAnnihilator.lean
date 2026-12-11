-- Prove2me | Theorems.hex_91.hex_22.Thm_GlobalTheory_HodgeSubExists_mem_of_forall_dualAnnihilator
-- name    : GlobalTheory.HodgeSubExists.mem_of_forall_dualAnnihilator
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T16:10:25.365606+00:00
-- url     : https://prove2.me/theorems/9122b5be-b9f9-5f7c-bb60-63293e9097e0
-- title:
--   Hodge Sub Exists: mem of forall dual Annihilator
-- statement:
--   The Hodge Sub Exists construction uses the mem of forall dual Annihilator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeSubbundleCorrespondentExists.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeSubbundleCorrespondentExists.lean#L17-L27

import Mathlib
import Definitions.hex_24.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeIntoDeRhamInjectiveImports
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_ab.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOnAff
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_7f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeCorrespondenceSurjective
import Definitions.hex_0a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeSubbundleCorrespondentExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  GlobalTheory.DeRham GlobalTheory.DeRhamSheaf GlobalTheory.LieVB MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory GlobalTheory.HodgeSubExists

theorem GlobalTheory.HodgeSubExists.mem_of_forall_dualAnnihilator {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Projective R M] {W N : Submodule R M} (hWN : IsCompl W N) {c : M}
    (hc : ∀ φ ∈ W.dualAnnihilator, φ c = 0) : c ∈ W := by sorry

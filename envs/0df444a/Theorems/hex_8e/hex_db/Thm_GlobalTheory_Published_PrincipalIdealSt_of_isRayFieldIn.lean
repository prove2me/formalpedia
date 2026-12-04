-- Prove2me | Theorems.hex_8e.hex_db.Thm_GlobalTheory_Published_PrincipalIdealSt_of_isRayFieldIn
-- name    : GlobalTheory.Published.PrincipalIdealSt.of_isRayFieldIn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T08:18:40.97249+00:00
-- url     : https://prove2.me/theorems/8edbafa0-b799-5911-ac62-ea9aed44f60f
-- title:
--   Principal Ideal St: of is Ray Field In
-- statement:
--   The Principal Ideal St construction uses the of is Ray Field In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/IsPrincipalMapOfAlgHom.lean#L102-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/IsPrincipalMapOfAlgHom.lean#L102-L110

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_a2.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsPrincipalMapOfAlgHom_99e15ce9d6e304c2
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
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.Mem.Fld
open GlobalTheory GlobalTheory.Published
open GlobalTheory.HilbertClass
variable {K L M : Type} [Field K] [NumberField K] [IsTotallyComplex K] [Field L] [NumberField L] [Algebra K L]
  [Field M] [Algebra K M]

theorem GlobalTheory.Published.PrincipalIdealSt.of_isRayFieldIn (H : PrincipalIdealSt) (hR : RayField) {E : Type} [Field E] [NumberField E]
    [IsTotallyComplex E] {φ : E →+* ℂ} {𝔮 : Ideal (𝓞 E)} (h𝔮 : 𝔮 ≠ ⊥) {R N : IntermediateField ℚ ℂ}
    (h : IsRayFieldIn φ 𝔮 R) (hle : R ≤ N) (𝔞 : Ideal (𝓞 E)) :
    (𝔞.map (RingOfIntegers.mapRingHom (φ.codRestrict N fun x => hle (h.emb_mem x)))).IsPrincipal := by sorry

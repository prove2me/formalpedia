-- Prove2me | Theorems.hex_90.hex_f6.Thm_GlobalTheory_HilbertClass_isPrincipal_map_of_algHom
-- name    : GlobalTheory.HilbertClass.isPrincipal_map_of_algHom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:19:59.471036+00:00
-- url     : https://prove2.me/theorems/90f6bf88-388a-567d-8d46-57c469329be5
-- title:
--   Hilbert Class: is Principal map of alg Hom
-- statement:
--   The Hilbert Class construction uses the is Principal map of alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/IsPrincipalMapOfAlgHom.lean#L71-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/IsPrincipalMapOfAlgHom.lean#L71-L78

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_a2.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsPrincipalMapOfAlgHom_99e15ce9d6e304c2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.HilbertClass
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
omit [NumberField K] [IsTotallyComplex K]

theorem GlobalTheory.HilbertClass.isPrincipal_map_of_algHom {L M : Type} [Field L] [Algebra K L] [Field M] [Algebra K M] (f : L →ₐ[K] M)
    {𝔞 : Ideal (𝓞 K)} (h : (𝔞.map (algebraMap (𝓞 K) (𝓞 L))).IsPrincipal) :
    (𝔞.map (algebraMap (𝓞 K) (𝓞 M))).IsPrincipal := by sorry

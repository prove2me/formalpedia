-- Prove2me | Theorems.hex_b5.hex_33.Thm_GlobalTheory_Published_PrincipalIdealSt_of_algHom
-- name    : GlobalTheory.Published.PrincipalIdealSt.of_algHom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T08:18:41.17248+00:00
-- url     : https://prove2.me/theorems/b533e47d-495a-5273-8f1d-4222afe1f1a5
-- title:
--   Principal Ideal St: of alg Hom
-- statement:
--   The Principal Ideal St construction uses the of alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/IsPrincipalMapOfAlgHom.lean#L89-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/IsPrincipalMapOfAlgHom.lean#L89-L91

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
open GlobalTheory GlobalTheory.Published
open GlobalTheory.HilbertClass
variable {K L M : Type} [Field K] [NumberField K] [IsTotallyComplex K] [Field L] [NumberField L] [Algebra K L]
  [Field M] [Algebra K M]

theorem GlobalTheory.Published.PrincipalIdealSt.of_algHom (H : PrincipalIdealSt) (h : IsRayField K L ⊤) (f : L →ₐ[K] M)
    (𝔞 : Ideal (𝓞 K)) : (𝔞.map (algebraMap (𝓞 K) (𝓞 M))).IsPrincipal := by sorry

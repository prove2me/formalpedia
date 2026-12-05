-- Prove2me | Theorems.hex_7c.hex_8f.Thm_GlobalTheory_UnramDiscr_unramIn_iff_natAbs_discr
-- name    : GlobalTheory.UnramDiscr.unramIn_iff_natAbs_discr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:37:53.844833+00:00
-- url     : https://prove2.me/theorems/7c8fdb51-9e25-5f29-8549-dfcf5d1b3ac4
-- title:
--   Unram Discr: unram In iff nat Abs discr
-- statement:
--   The Unram Discr construction uses the unram In iff nat Abs discr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnramInIffDifferentIdealEqTop.lean#L57-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnramInIffDifferentIdealEqTop.lean#L57-L72

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramInIffDifferentIdealEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.NT
open GlobalTheory GlobalTheory.UnramDiscr
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
omit K L

theorem GlobalTheory.UnramDiscr.unramIn_iff_natAbs_discr :
    ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
      (∀ 𝔭 : HeightOneSpectrum (𝓞 K), UnramIn L 𝔭) ↔
        (discr L).natAbs = (discr K).natAbs ^ Module.finrank K L := by sorry

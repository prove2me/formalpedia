-- Prove2me | Theorems.hex_7b.hex_17.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_measurableConstSMul_subgroup
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.measurableConstSMul_subgroup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:58:45.730977+00:00
-- url     : https://prove2.me/theorems/7b17d091-3f36-5834-ab34-27aa23a7bf9d
-- title:
--   Unfold: measurable Const SMul subgroup
-- statement:
--   The Unfold construction uses the measurable Const SMul subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/FamilyMassVolumeIdentityOfClassDecomp.lean#L11-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/FamilyMassVolumeIdentityOfClassDecomp.lean#L11-L11

import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremTwoFamilyOfVolume
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.measurableConstSMul_subgroup (Γ : Subgroup G) : MeasurableConstSMul Γ G := by sorry

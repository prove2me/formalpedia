-- Prove2me | Theorems.hex_9d.hex_ad.Thm_GroundTheory_Automorphic_GJStandardL_hasProd_compl_of_hasProd
-- name    : GroundTheory.Automorphic.GJStandardL.hasProd_compl_of_hasProd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:47:34.190326+00:00
-- url     : https://prove2.me/theorems/9dad88c9-433b-5170-9d17-766032547fe4
-- title:
--   GJStandard L: has Prod compl of has Prod
-- statement:
--   The GJStandard L construction uses the has Prod compl of has Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLPartial.lean#L58-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLPartial.lean#L58-L75

import Mathlib
import Definitions.hex_fd.hex_a4.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEuler
import Definitions.hex_7a.hex_7b.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsSiegel
import Definitions.hex_95.hex_c9.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLPartial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
set_option linter.unusedSectionVars false

theorem GroundTheory.Automorphic.GJStandardL.hasProd_compl_of_hasProd {ι : Type*} {f : ι → ℂ} {a : ℂ} (h : HasProd f a) (S : Finset ι)
    (hS : ∀ i ∈ S, f i ≠ 0) :
    HasProd (fun i : {i // i ∉ S} ↦ f i) (a / ∏ i ∈ S, f i) := by sorry

-- Prove2me | Theorems.hex_4d.hex_6e.Thm_GroundTheory_Automorphic_Reduction_adelicNorm_single_one
-- name    : GroundTheory.Automorphic.Reduction.adelicNorm_single_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T06:05:57.400455+00:00
-- url     : https://prove2.me/theorems/4d6e006b-ac33-41f9-a397-2fafdea5f4f1
-- title:
--   Reduction: adelic Norm single one
-- statement:
--   The Reduction construction uses the adelic Norm single one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionCore.lean#L152-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionCore.lean#L152-L184

import Mathlib
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_25.hex_a4.Def_GroundTheory_AutomorphicForms_ReductionBlock
import Definitions.hex_2b.hex_ad.Def_GroundTheory_AutomorphicForms_ReductionDirichlet
import Definitions.hex_f7.hex_f1.Def_GroundTheory_AutomorphicForms_ReductionCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Automorphic.Reduction.adelicNorm_single_one {n : ℕ} (i : Fin n) :
    adelicNorm (Pi.single i (1 : 𝔸[K]) : Fin n → 𝔸[K]) = 1 := by sorry

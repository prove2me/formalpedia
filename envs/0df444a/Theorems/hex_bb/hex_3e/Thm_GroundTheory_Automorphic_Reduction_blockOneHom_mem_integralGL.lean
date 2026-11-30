-- Prove2me | Theorems.hex_bb.hex_3e.Thm_GroundTheory_Automorphic_Reduction_blockOneHom_mem_integralGL
-- name    : GroundTheory.Automorphic.Reduction.blockOneHom_mem_integralGL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:58:29.667343+00:00
-- url     : https://prove2.me/theorems/bb3e40a6-a6aa-4a27-8d69-bd071a2b4f1e
-- title:
--   Reduction: block One Hom mem integral GL
-- statement:
--   The Reduction construction uses the block One Hom mem integral GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionCore.lean#L134-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionCore.lean#L134-L145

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

theorem GroundTheory.Automorphic.Reduction.blockOneHom_mem_integralGL {m : ℕ} (v : HeightOneSpectrum (𝓞 K))
    {k : GL (Fin m) (v.adicCompletion K)} (hk : k ∈ GLnLocal.integralGL (v.adicCompletion K) m) :
    blockOneHom k ∈ GLnLocal.integralGL (v.adicCompletion K) (m + 1) := by sorry

-- Prove2me | Theorems.hex_78.hex_3b.Thm_GroundTheory_LocalField_inertiaDegree_top_unramifiedDegree
-- name    : GroundTheory.LocalField.inertiaDegree_top_unramifiedDegree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:41:34.379522+00:00
-- url     : https://prove2.me/theorems/783b8854-75f1-52e1-8098-de436c431fb5
-- title:
--   Local Field: inertia Degree top unramified Degree
-- statement:
--   The Local Field construction uses the inertia Degree top unramified Degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalReciprocityFinite.lean#L135-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalReciprocityFinite.lean#L135-L141

import Mathlib
import Definitions.hex_24.hex_44.Def_GroundTheory_LocalFields_LocalAxiom
import Definitions.hex_94.hex_b1.Def_GroundTheory_LocalFields_LocalReciprocityLimitAbstract
import Definitions.hex_ea.hex_7c.Def_GroundTheory_LocalFields_LocalReciprocityFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

theorem GroundTheory.LocalField.inertiaDegree_top_unramifiedDegree :
    inertiaDegree (unramifiedDegree K Ω)
      ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω)) = 1 := by sorry

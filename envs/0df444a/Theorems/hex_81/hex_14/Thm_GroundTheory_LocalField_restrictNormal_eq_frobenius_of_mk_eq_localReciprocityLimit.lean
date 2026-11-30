-- Prove2me | Theorems.hex_81.hex_14.Thm_GroundTheory_LocalField_restrictNormal_eq_frobenius_of_mk_eq_localReciprocityLimit
-- name    : GroundTheory.LocalField.restrictNormal_eq_frobenius_of_mk_eq_localReciprocityLimit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:07:24.773292+00:00
-- url     : https://prove2.me/theorems/8114ef21-ab92-577a-916d-669c04845512
-- title:
--   Local Field: restrict Normal eq frobenius of mk eq local Reciprocity Limit
-- statement:
--   The Local Field construction uses the restrict Normal eq frobenius of mk eq local Reciprocity Limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalReciprocityUniversal.lean#L282-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalReciprocityUniversal.lean#L282-L287

import Mathlib
import Definitions.hex_ea.hex_7c.Def_GroundTheory_LocalFields_LocalReciprocityFinite
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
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
open ProfiniteInteger

theorem GroundTheory.LocalField.restrictNormal_eq_frobenius_of_mk_eq_localReciprocityLimit {π : Kˣ}
    (hπ : ord (π : K) = 1) {g : Ω ≃ₐ[K] Ω}
    (hg : (g : TopologicalAbelianization (Ω ≃ₐ[K] Ω)) = localReciprocityLimit K Ω π) :
    g.restrictNormal (maximalUnramifiedExtension K Ω) = maximalUnramifiedExtensionFrobenius K Ω := by sorry

-- Prove2me | Theorems.hex_51.hex_c4.Thm_GroundTheory_LocalField_norm_transportField
-- name    : GroundTheory.LocalField.norm_transportField
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:20:22.625156+00:00
-- url     : https://prove2.me/theorems/51c43d77-95b3-5b29-b730-e56d942b9150
-- title:
--   Local Field: norm transport Field
-- statement:
--   The Local Field construction uses the norm transport Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinTransport.lean#L122-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinTransport.lean#L122-L124

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable {K K' Ω Ω' : Type*} [Field K] [Field K'] [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K' Ω']
  (e : K ≃+* K') (ε : Ω ≃+* Ω') (hε : ∀ x : K, ε (algebraMap K Ω x) = algebraMap K' Ω' (e x))

theorem GroundTheory.LocalField.norm_transportField (M : IntermediateField K Ω) (z : M) :
    e (Algebra.norm K z) = Algebra.norm K' (transportFieldEquiv e ε hε M z) := by sorry

-- Prove2me | Theorems.hex_7d.hex_b5.Thm_GlobalTheory_T_ring_map_from_affine_opens
-- name    : GlobalTheory.T.ring_map_from_affine_opens
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:34:21.688099+00:00
-- url     : https://prove2.me/theorems/7db5d2ce-ecf6-4fe4-9439-d850290a115f
-- title:
--   T: ring map from affine opens
-- statement:
--   The T construction uses the ring map from affine opens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingMapFromAffineOpens.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingMapFromAffineOpens.lean#L8-L9

import Mathlib
import Definitions.hex_42.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenominatorPowerSummable
import Mathlib
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSecAlgTop
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingMapFromAffineOpens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ring_map_from_affine_opens : ∀ (Z : Scheme.{0}) (R : Type) [CommRing R] (φ : ∀ U : Z.affineOpens, R →+* Γ(Z, U)), (∀ (U V : Z.affineOpens) (h : (U : Z.Opens) ≤ V), (Z.presheaf.map (homOfLE h).op).hom.comp (φ V) = φ U) → ∃! Φ : R →+* Γ(Z, ⊤), ∀ U : Z.affineOpens, (Z.presheaf.map (homOfLE (le_top : (U : Z.Opens) ≤ ⊤)).op).hom.comp Φ = φ U := by sorry

-- Prove2me | Theorems.hex_94.hex_4e.Thm_GlobalTheory_HilbAff_isPullback_fromSpec_app_rank
-- name    : GlobalTheory.HilbAff.isPullback_fromSpec_app_rank
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:55:49.834695+00:00
-- url     : https://prove2.me/theorems/944e6c71-7a53-5fc6-b401-27f0e3667646
-- title:
--   Hilb Aff: is Pullback from Spec app rank
-- statement:
--   The Hilb Aff construction uses the is Pullback from Spec app rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertSectionsRankAtStalk.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertSectionsRankAtStalk.lean#L10-L14

import Mathlib
import Definitions.hex_da.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasicIff
import Definitions.hex_4f.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSectionsRankAtStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.HilbAff

theorem GlobalTheory.HilbAff.isPullback_fromSpec_app_rank {X Y : Scheme.{0}} (π : X ⟶ Y) {W : Y.Opens}
    (hW : IsAffineOpen W) (hV : IsAffineOpen (π ⁻¹ᵁ W)) :
    IsPullback hV.fromSpec (Spec.map (π.app W)) π hW.fromSpec := by sorry

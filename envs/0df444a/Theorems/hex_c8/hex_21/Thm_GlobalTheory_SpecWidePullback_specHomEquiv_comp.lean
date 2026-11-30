-- Prove2me | Theorems.hex_c8.hex_21.Thm_GlobalTheory_SpecWidePullback_specHomEquiv_comp
-- name    : GlobalTheory.SpecWidePullback.specHomEquiv_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:52:26.597376+00:00
-- url     : https://prove2.me/theorems/c821e546-9bfe-43c7-a0c5-3f3266ae2248
-- title:
--   Spec Wide Pullback: spec Hom Equiv comp
-- statement:
--   The Spec Wide Pullback construction uses the spec Hom Equiv comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecWidePushoutIsoWidePullbackYoneda.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecWidePushoutIsoWidePullbackYoneda.lean#L14-L16

import Mathlib
import Definitions.hex_5f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecWidePushoutIsoWidePullbackYoneda
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.SpecWidePullback

theorem GlobalTheory.SpecWidePullback.specHomEquiv_comp (X : Scheme.{0}) {R R' : CommRingCat.{0}} (ψ : R' ⟶ R) (φ : R ⟶ Γ(X, ⊤)) :
    specHomEquiv X R' (ψ ≫ φ) = specHomEquiv X R φ ≫ Spec.map ψ := by sorry

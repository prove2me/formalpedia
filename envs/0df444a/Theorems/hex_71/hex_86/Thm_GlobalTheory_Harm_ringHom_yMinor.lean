-- Prove2me | Theorems.hex_71.hex_86.Thm_GlobalTheory_Harm_ringHom_yMinor
-- name    : GlobalTheory.Harm.ringHom_yMinor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:33:54.832563+00:00
-- url     : https://prove2.me/theorems/718635bb-37eb-401b-a9b9-0b1466520e51
-- title:
--   Harm: ring Hom y Minor
-- statement:
--   The Harm construction uses the ring Hom y Minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L143-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L143-L146

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' κ'' : Type*}
variable [Fintype κ]

theorem GlobalTheory.Harm.ringHom_yMinor [Fintype κ'] (F : Poly R T p q κ →+* Poly S T p q κ') (t : T) (i : Fin q)
    (φ : Fin q → κ → R) (φ' : Fin q → κ' → S)
    (h : ∀ a b, F (yForm t a (φ b)) = yForm t a (φ' b)) : F (yMinor t i φ) = yMinor t i φ' := by sorry

-- Prove2me | Theorems.hex_af.hex_d0.Thm_GlobalTheory_NewPrime_rect_map
-- name    : GlobalTheory.NewPrime.rect_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:58:54.879562+00:00
-- url     : https://prove2.me/theorems/afd0ccbd-40f7-5c20-8a2c-52e0038fba83
-- title:
--   New Prime: rect map
-- statement:
--   The New Prime construction uses the rect map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComparisonCocycles.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComparisonCocycles.lean#L12-L15

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_23.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComparisonCocycles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate
noncomputable section
open GlobalTheory GlobalTheory.NewPrime
variable {A : Type} [CommRing A] {a r : ℕ}

theorem GlobalTheory.NewPrime.rect_map {B B' : Type} [AddCommGroup B] [Module A B] [AddCommGroup B'] [Module A B'] (p : B →ₗ[A] B')
    (Z : Matrix (Fin r) (Fin a) A) (x : Fin a → B) : p.compLeft (Fin r) (rect Z x) = rect Z (p ∘ x) := by sorry

-- Prove2me | Theorems.hex_d9.hex_31.Thm_GlobalTheory_TypeLeaf_tameGen_image_mem_zpowers
-- name    : GlobalTheory.TypeLeaf.tameGen_image_mem_zpowers
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:11:23.654065+00:00
-- url     : https://prove2.me/theorems/d9312e26-b520-58a6-a69a-f8b5fd803541
-- title:
--   Type Leaf: tame Gen image mem zpowers
-- statement:
--   The Type Leaf construction uses the tame Gen image mem zpowers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameGeneratorImageEqCoprimePow.lean#L8-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameGeneratorImageEqCoprimePow.lean#L8-L26

import Mathlib
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_22.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameGeneratorImageEqCoprimePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.TypeLeaf

theorem GlobalTheory.TypeLeaf.tameGen_image_mem_zpowers {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    (A : ValuationSubring Ω) (γ γ' : G E Ω) (h : TameGenAt A γ) (h' : TameGenAt A γ')
    {M : Type} [Group M] (φ : G E Ω →* M) (hk : IsOpen (φ.ker : Set (G E Ω)))
    (hw : ∀ s : G E Ω, (∀ y : Ω, y ≠ 0 → A.valuation (s y / y - 1) < 1) → φ s = 1) :
    φ γ' ∈ Subgroup.zpowers (φ γ) := by sorry

-- Prove2me | Theorems.hex_c9.hex_13.Thm_GlobalTheory_Ord2_PairSpan_coc_conj
-- name    : GlobalTheory.Ord2.PairSpan.coc_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T10:45:30.773996+00:00
-- url     : https://prove2.me/theorems/c9130242-d83a-5aa4-9be8-dc195c21f55c
-- title:
--   Pair Span: coc conj
-- statement:
--   The Pair Span construction uses the coc conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CocyclePairAlternatingNeOnCycloKernel.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CocyclePairAlternatingNeOnCycloKernel.lean#L26-L31

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_72.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CocyclePairAlternatingNeOnCycloKernel
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_fb.hex_dd.Thm_GlobalTheory_Cut_ShaBound_coc_conj
import Theorems.hex_31.hex_0d.Thm_GlobalTheory_ResSel_SpanOddPf_coc_conj
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.PairSpan
variable {Γ k : Type} [Group Γ] [Field k]

theorem GlobalTheory.Ord2.PairSpan.coc_conj {n : ℕ} (ρ : Γ →* GL (Fin n) k) (y : Γ → Fin n → k)
    (hy : ∀ g h, y (g * h) = y g + (ρ g : Matrix (Fin n) (Fin n) k) *ᵥ y h) (s g : Γ) (hg : ρ g = 1) :
    y (s * g * s⁻¹) = (ρ s : Matrix (Fin n) (Fin n) k) *ᵥ y g := by sorry

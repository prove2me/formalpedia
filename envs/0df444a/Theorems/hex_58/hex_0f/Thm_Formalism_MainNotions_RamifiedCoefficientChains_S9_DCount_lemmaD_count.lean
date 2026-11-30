-- Prove2me | Theorems.hex_58.hex_0f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DCount_lemmaD_count
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount.lemmaD_count
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:50:03.242926+00:00
-- url     : https://prove2.me/theorems/580f40cd-b819-5659-a142-04526d6b45a8
-- title:
--   DCount: lemma D count
-- statement:
--   The DCount construction uses the lemma D count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthNeTopOfSmul.lean#L131-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthNeTopOfSmul.lean#L131-L251

import Mathlib
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_87.hex_19.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthNeTopOfSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
open Module PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {R : Type} [AddCommGroup R] [Module O R]
variable [Module.Free O R] [Module.Finite O R]

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount.lemmaD_count (l : O) (hl0 : l ≠ 0) (hlm : l ∈ IsLocalRing.maximalIdeal O)
    (q : Module.End O R) (hq : IsNilpotent q) (R' : Submodule O R) (hR'q : ∀ x ∈ R', q x ∈ R')
    (m' : ℕ) (k : Fin m' → ℕ) (e : ↥R' ≃ₗ[O] ((j : Fin m') → Aq O (k j)))
    (he : ∀ (x : ↥R') (j : Fin m'), e ⟨q x, hR'q x x.2⟩ j = Ideal.Quotient.mk _ X * e x j)
    (c : ℕ) (hsat : ∀ z : R, ∀ t : ℕ, l ^ t • z ∈ R' → l ^ c • z ∈ R')
    (ρ : ℕ) (hρ : finrank O (R ⧸ satL l R') ≤ ρ) :
    Module.length O (R ⧸ (R' ⊔ LinearMap.range (q - l • (1 : Module.End O R)))) ≤
      ((ρ + c * m' : ℕ) : ℕ∞) * Module.length O (O ⧸ Ideal.span {l}) := by sorry

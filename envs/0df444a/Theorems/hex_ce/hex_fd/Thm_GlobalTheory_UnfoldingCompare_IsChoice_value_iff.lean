-- Prove2me | Theorems.hex_ce.hex_fd.Thm_GlobalTheory_UnfoldingCompare_IsChoice_value_iff
-- name    : GlobalTheory.UnfoldingCompare.IsChoice.value_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:12:07.477129+00:00
-- url     : https://prove2.me/theorems/cefdc4e7-81b9-52d5-b407-c714355a5a47
-- title:
--   Is Choice: value iff
-- statement:
--   The Is Choice construction uses the value iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FundamentalDomainNeZero.lean#L34-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FundamentalDomainNeZero.lean#L34-L49

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_34.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeTensorUnfolding
import Definitions.hex_b2.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InfiniteCoordinateUnfold
import Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FundamentalDomainNeZero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnfoldingCompare
open NumberField MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open scoped ENNReal TensorProduct

theorem GlobalTheory.UnfoldingCompare.IsChoice.value_iff {X : Type} {T : ((X → ℝ≥0∞) → Prop) → Prop} (hT : IsChoice T)
    (p : X → Prop) (x₀ : X) (h₀ : p x₀) (L : X → ℝ≥0∞) {m : ℝ≥0∞} (hm : m ≠ 0) (hm' : m ≠ ⊤) :
    T (fun f => ∀ x, p x → L x = m * f x) ↔
      ∀ x, p x → ∃ I, T (fun f => f x = I) ∧ L x = m * I := by sorry

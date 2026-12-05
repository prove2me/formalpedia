-- Prove2me | Theorems.hex_cc.hex_53.Thm_GlobalTheory_TermRow_val_of_split
-- name    : GlobalTheory.TermRow.val_of_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:40:51.423485+00:00
-- url     : https://prove2.me/theorems/cc53304d-3e3a-5352-98d9-98aeb5ee4863
-- title:
--   Term Row: val of split
-- statement:
--   The Term Row construction uses the val of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowLatticeTermAdaptedNormalForm.lean#L18-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowLatticeTermAdaptedNormalForm.lean#L18-L42

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_be.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeTermAdaptedNormalForm
import Theorems.hex_a6.hex_70.Thm_Formalism_L2_SG_Pf_ChiNHomPf_hfe
import Theorems.hex_a3.hex_38.Thm_Formalism_L2_SG_Pf_ChiNMul_hfe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions
open GlobalTheory GlobalTheory.TermRow
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem GlobalTheory.TermRow.val_of_split {T : E} (F : Formalism.MainNotions.S.FlagG S r T) (𝔡 : Ideal (𝓞 E)) (Λ L : Submodule (𝓞 E) S.V)
    (f : Fin r → S.V) (hff : ∀ a b, S.hT (f a) (f b) = 0)
    (hfe : ∀ a b, S.hT (f a) (F.e b) = if a = b then 1 else 0) (hLf : ∀ x ∈ L, ∀ a, S.hT (f a) x = 0)
    (hΛ : Λ = Formalism.L2.SG.Saturated.latSpan (aaI 𝔡) F.e ⊔ L ⊔
      Formalism.L2.SG.Saturated.latSpan (fun a => (aaI 𝔡 a)⁻¹) f) :
    ∀ c, ∀ y ∈ Λ, S.hT (f c) y ∈ (aaI 𝔡 c : Submodule (𝓞 E) E) := by sorry

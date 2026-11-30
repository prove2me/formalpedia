-- Prove2me | Theorems.hex_c9.hex_b8.Thm_GlobalTheory_St_G_exists_zsmul_mem_of_span
-- name    : GlobalTheory.St.G.exists_zsmul_mem_of_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:17:22.701452+00:00
-- url     : https://prove2.me/theorems/c9b85b1a-b18b-528e-a872-4c8370a951b2
-- title:
--   G: exists zsmul mem of span
-- statement:
--   The G construction uses the exists zsmul mem of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalSpanOfLatticeAtPlaceEqForAlmostAllPlaces.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalSpanOfLatticeAtPlaceEqForAlmostAllPlaces.lean#L17-L26

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_9d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntSmulIsIntegral
import Definitions.hex_73.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalSpanOfLatticeAtPlaceEqForAlmostAllPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.St.G.exists_zsmul_mem_of_span (M : Submodule (𝓞 E) (Fin n → E))
    (hM : Submodule.span E (M : Set (Fin n → E)) = ⊤) (x : Fin n → E) :
    ∃ c : ℤ, c ≠ 0 ∧ c • x ∈ M := by sorry

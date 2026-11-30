-- Prove2me | Theorems.hex_b1.hex_26.Thm_GlobalTheory_St_G_Inter_hat_comap
-- name    : GlobalTheory.St.G.Inter.hat_comap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:20:49.287075+00:00
-- url     : https://prove2.me/theorems/b1269079-cedf-4a0f-9248-1902cdb2fe19
-- title:
--   Inter: hat comap
-- statement:
--   The Inter construction uses the hat comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MulVecMemLatS.lean#L221-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MulVecMemLatS.lean#L221-L261

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_46.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MulVecMemLatS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Inter

theorem GlobalTheory.St.G.Inter.hat_comap : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n k : ℕ) (Q : Matrix (Fin n) (Fin k) E), Function.Injective Q.mulVec → ∀ (L : Submodule (𝓞 E) (Fin n → E)), IsLat L → IsLat (L.comap (Q.mulVecLin.restrictScalars (𝓞 E))) ∧ ∀ x : Fin k → E ⊗[F] Ad F, x ∈ hat F (L.comap (Q.mulVecLin.restrictScalars (𝓞 E))) ↔ (Q.map (inclE (F := F) (Ad F))) *ᵥ x ∈ hat F L := by sorry

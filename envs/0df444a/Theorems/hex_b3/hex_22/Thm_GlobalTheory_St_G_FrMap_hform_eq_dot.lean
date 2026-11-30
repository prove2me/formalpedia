-- Prove2me | Theorems.hex_b3.hex_22.Thm_GlobalTheory_St_G_FrMap_hform_eq_dot
-- name    : GlobalTheory.St.G.FrMap.hform_eq_dot
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:56:55.416056+00:00
-- url     : https://prove2.me/theorems/b322a3cf-8e95-5c58-aefa-a87e34612305
-- title:
--   Fr Map: hform eq dot
-- statement:
--   The Fr Map construction uses the hform eq dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TransportFrameAlongUnitaryAdelic.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TransportFrameAlongUnitaryAdelic.lean#L10-L12

import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_ff.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportFrameAlongUnitaryAdelic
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
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.FrMap

theorem GlobalTheory.St.G.FrMap.hform_eq_dot {A : Type} [CommRing A] {n : ℕ} (s : A →+* A) (J : Matrix (Fin n) (Fin n) A)
    (x y : Fin n → A) : hform s J x y = (fun i => s (x i)) ⬝ᵥ (J *ᵥ y) := by sorry

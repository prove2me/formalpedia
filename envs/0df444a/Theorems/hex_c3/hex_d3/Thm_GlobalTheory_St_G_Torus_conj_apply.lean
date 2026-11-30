-- Prove2me | Theorems.hex_c3.hex_d3.Thm_GlobalTheory_St_G_Torus_conj_apply
-- name    : GlobalTheory.St.G.Torus.conj_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:10:11.927214+00:00
-- url     : https://prove2.me/theorems/c3d36c15-69e3-5549-858e-072bfd56fcb8
-- title:
--   Torus: conj apply
-- statement:
--   The Torus construction uses the conj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiagonalTorusTransitiveGenericCharacters.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiagonalTorusTransitiveGenericCharacters.lean#L23-L27

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_83.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiagonalTorusTransitiveGenericCharacters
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
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Torus

theorem GlobalTheory.St.G.Torus.conj_apply {k : Type} [Field k] {n : ℕ} (d : Fin n → kˣ) (M : Matrix (Fin n) (Fin n) k) (x y : Fin n) :
    (diagonal (fun i => ((d i)⁻¹ : kˣ).1) * M * diagonal (fun i => (d i).1) : Matrix (Fin n) (Fin n) k) x y
      = (((d x)⁻¹ * d y : kˣ) : k) * M x y := by sorry

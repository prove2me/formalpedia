-- Prove2me | Theorems.hex_d8.hex_2c.Thm_GlobalTheory_PlaneSkewDual_form_add_right
-- name    : GlobalTheory.PlaneSkewDual.form_add_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:08:58.287816+00:00
-- url     : https://prove2.me/theorems/d82cb768-3c49-53b8-a698-714f78f9b935
-- title:
--   Plane Skew Dual: form add right
-- statement:
--   The Plane Skew Dual construction uses the form add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthogonalComplementHyperbolicPlaneLatticeSelfDu.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthogonalComplementHyperbolicPlaneLatticeSelfDu.lean#L13-L18

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLowLat
import Definitions.hex_e4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalComplementHyperbolicPlaneLatticeSelfDu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.PlaneSkew
noncomputable section
open GlobalTheory GlobalTheory.PlaneSkewDual
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.PlaneSkewDual.form_add_right (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (a b c : Fin n → E) :
    form σ J a (b + c) = form σ J a b + form σ J a c := by sorry

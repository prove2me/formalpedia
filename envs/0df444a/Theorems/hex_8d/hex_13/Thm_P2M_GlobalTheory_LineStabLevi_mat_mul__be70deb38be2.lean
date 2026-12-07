-- Prove2me | Theorems.hex_8d.hex_13.Thm_P2M_GlobalTheory_LineStabLevi_mat_mul__be70deb38be2
-- name    : P2M_GlobalTheory_LineStabLevi_mat_mul__be70deb38be2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:13:48.926153+00:00
-- url     : https://prove2.me/theorems/8d131ca7-3d8c-5c80-9c40-e19cfaeeeae8
-- title:
--   P2 M Global Theory Line Stab Levi mat mul  be70deb38be2: P2 M Global Theory Line Stab Levi mat mul  be70deb38be2
-- statement:
--   The P2 M Global Theory Line Stab Levi mat mul  be70deb38be2 construction uses the P2 M Global Theory Line Stab Levi mat mul  be70deb38be2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLineScalarCharacter.lean#L277-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLineScalarCharacter.lean#L277-L277

import Mathlib
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalTorusFactorization
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_15.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLineScalarCharacter
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LineStabLevi
open GlobalTheory.PlaneLeviExt GlobalTheory.PlaneLeviAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d d₁ : ℕ} {hd : d = d₁ + 2} {H : Plane E d d₁}

theorem P2M_GlobalTheory_LineStabLevi_mat_mul__be70deb38be2 {σ : E →ₐ[F] E} {J : Matrix (Fin d) (Fin d) E} (g h : UA σ J) : mat (g * h) = mat g * mat h := by sorry

alias «GlobalTheory».«LineStabLevi».«mat_mul'» := P2M_GlobalTheory_LineStabLevi_mat_mul__be70deb38be2

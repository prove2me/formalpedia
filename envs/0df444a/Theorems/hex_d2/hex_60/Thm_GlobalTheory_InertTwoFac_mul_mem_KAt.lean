-- Prove2me | Theorems.hex_d2.hex_60.Thm_GlobalTheory_InertTwoFac_mul_mem_KAt
-- name    : GlobalTheory.InertTwoFac.mul_mem_KAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T21:04:39.635232+00:00
-- url     : https://prove2.me/theorems/d26005f2-c779-5179-b7d7-478b659b3758
-- title:
--   Inert Two Fac: mul mem KAt
-- statement:
--   The Inert Two Fac construction uses the mul mem KAt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceStabilizerTwoFactorDecomposition.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceStabilizerTwoFactorDecomposition.lean#L16-L26

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_eb.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewCayleyInertPlaceStabilizerStatement
import Definitions.hex_87.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvTwoSmulMemAdelicLatticeAtFinitePlaceStatement
import Definitions.hex_29.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CayleyTransformMemUnitaryLatticeStabilizerStatement
import Definitions.hex_ec.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceStabilizerTwoFactorDecomposition
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertTwoFac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.InertTwoFac.mul_mem_KAt {σ : E →ₐ[F] E} {d : ℕ} {W : Spc F E d} {v : Pl F} {g h : UA σ W.J}
    (hg : g ∈ GlobalTheory.InertSph.KAt σ W v) (hh : h ∈ GlobalTheory.InertSph.KAt σ W v) : g * h ∈ GlobalTheory.InertSph.KAt σ W v := by sorry

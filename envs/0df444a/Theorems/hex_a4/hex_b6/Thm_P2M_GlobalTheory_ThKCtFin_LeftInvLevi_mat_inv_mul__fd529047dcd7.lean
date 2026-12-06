-- Prove2me | Theorems.hex_a4.hex_b6.Thm_P2M_GlobalTheory_ThKCtFin_LeftInvLevi_mat_inv_mul__fd529047dcd7
-- name    : P2M_GlobalTheory_ThKCtFin_LeftInvLevi_mat_inv_mul__fd529047dcd7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:48:43.283803+00:00
-- url     : https://prove2.me/theorems/a4b6c31e-cf5c-5595-b692-4eb7a6d2ef6e
-- title:
--   P2 M Global Theory Th KCt Fin Left Inv Levi mat inv mul  fd529047dcd7: P2 M Global Theory Th KCt Fin Left Inv Levi mat inv mul  fd529047dcd7
-- statement:
--   The P2 M Global Theory Th KCt Fin Left Inv Levi mat inv mul  fd529047dcd7 construction uses the P2 M Global Theory Th KCt Fin Left Inv Levi mat inv mul  fd529047dcd7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneAutomorphicFunctionTwist.lean#L121-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneAutomorphicFunctionTwist.lean#L121-L122

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLeviLeviElt
import Definitions.hex_8d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSqFundamentalDomain
import Definitions.hex_bc.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralStatement
import Definitions.hex_fb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementAdaptedStatement
import Definitions.hex_dc.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneAutomorphicFunctionTwist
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThKCtFin
noncomputable section
open GlobalTheory GlobalTheory.ThKCtFin GlobalTheory.ThKCtFin.LeftInvLevi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁}

theorem P2M_GlobalTheory_ThKCtFin_LeftInvLevi_mat_inv_mul__fd529047dcd7 (k : UA σ W.J) : mat k⁻¹ * mat k = 1 := by sorry

alias «GlobalTheory».«ThKCtFin».«LeftInvLevi».«mat_inv_mul'» := P2M_GlobalTheory_ThKCtFin_LeftInvLevi_mat_inv_mul__fd529047dcd7

-- Prove2me | Theorems.hex_80.hex_4b.Thm_GlobalTheory_UnipSpClosed_isClosed_carrierSet
-- name    : GlobalTheory.UnipSpClosed.isClosed_carrierSet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:19:25.801761+00:00
-- url     : https://prove2.me/theorems/804b8f46-09b9-5c91-bbd8-14497059b6ae
-- title:
--   Unip Sp Closed: is Closed carrier Set
-- statement:
--   The Unip Sp Closed construction uses the is Closed carrier Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentSubgroupClosed.lean#L101-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentSubgroupClosed.lean#L101-L158

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentSubgroupClosed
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
open GlobalTheory.Doubling
noncomputable section
open GlobalTheory GlobalTheory.UnipSpClosed
open Matrix GlobalTheory.ThKLiftCusp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E)
variable [T2Space (AE F E)] [IsTopologicalRing (AE F E)]

theorem GlobalTheory.UnipSpClosed.isClosed_carrierSet {d j : ℕ} (W : Spc F E d) (Y : Matrix (Fin d) (Fin j) E)
    (hY : Function.Injective Y.mulVec) : IsClosed (carrierSet σ W Y) := by sorry

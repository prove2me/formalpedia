-- Prove2me | Theorems.hex_4b.hex_e7.Thm_P2M_GlobalTheory_ThK_EvFactor_vecMulVec_mulVec__96345f10d59a
-- name    : P2M_GlobalTheory_ThK_EvFactor_vecMulVec_mulVec__96345f10d59a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:42:11.435714+00:00
-- url     : https://prove2.me/theorems/4be7a852-1a3b-5665-9bea-afb0f6e23a78
-- title:
--   P2 M Global Theory Th K Ev Factor vec Mul Vec mul Vec  96345f10d59a: P2 M Global Theory Th K Ev Factor vec Mul Vec mul Vec  96345f10d59a
-- statement:
--   The P2 M Global Theory Th K Ev Factor vec Mul Vec mul Vec  96345f10d59a construction uses the P2 M Global Theory Th K Ev Factor vec Mul Vec mul Vec  96345f10d59a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawIdentityConfigAEigen.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawIdentityConfigAEigen.lean#L26-L31

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRelG
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_e7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlane
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_3e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceMemSpanPureTensorsStatement
import Definitions.hex_45.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleAdaptedModelCompatibleStatement
import Definitions.hex_f8.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleAdaptedLagrangianDimStatement
import Definitions.hex_de.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedModelFunctionalEvalStatement
import Definitions.hex_4a.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigAEigen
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
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvFactor
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_ThK_EvFactor_vecMulVec_mulVec__96345f10d59a {m k l : Type} [Fintype k] {R : Type} [CommRing R] (x : m → R) (A : Matrix l k R)
    (z : k → R) : Matrix.vecMulVec x (A *ᵥ z) = Matrix.vecMulVec x z * Aᵀ := by sorry

alias «GlobalTheory».«ThK».«EvFactor».«vecMulVec_mulVec'» := P2M_GlobalTheory_ThK_EvFactor_vecMulVec_mulVec__96345f10d59a

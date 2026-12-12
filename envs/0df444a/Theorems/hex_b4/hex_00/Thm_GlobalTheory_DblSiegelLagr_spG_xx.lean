-- Prove2me | Theorems.hex_b4.hex_00.Thm_GlobalTheory_DblSiegelLagr_spG_xx
-- name    : GlobalTheory.DblSiegelLagr.spG_xx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:55:46.217412+00:00
-- url     : https://prove2.me/theorems/b4008114-0dd8-5921-98b2-f0d1066972d1
-- title:
--   Dbl Siegel Lagr: sp G xx
-- statement:
--   The Dbl Siegel Lagr construction uses the sp G xx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedModelTransfer.lean#L62-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedModelTransfer.lean#L62-L68

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_0d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneSeesaw
import Definitions.hex_05.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairTransferAlongPlane
import Definitions.hex_61.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSkewCm
import Definitions.hex_24.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxDoubledCoordinatesStatement
import Definitions.hex_a7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedModelTransfer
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
open GlobalTheory GlobalTheory.DblSiegelLagr
open GlobalTheory.MixXEvUniq
open GlobalTheory.MixXEvUniq
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n n₁ : ℕ} {β : Type} [Fintype β]

theorem GlobalTheory.DblSiegelLagr.spG_xx (J : Matrix (Fin n) (Fin n) E) (JB : Matrix β β (AE F E)) {x : Fin n → E} (h : form σ J x x = 0)
    (z z' : β → AE F E) :
    symp (R := AF F) (cA σ) (-1) (incM F J) JB (Matrix.vecMulVec (incV F x) z) (Matrix.vecMulVec (incV F x) z') = 0 := by sorry

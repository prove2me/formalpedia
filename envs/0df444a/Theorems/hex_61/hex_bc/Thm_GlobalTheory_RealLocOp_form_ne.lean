-- Prove2me | Theorems.hex_61.hex_bc.Thm_GlobalTheory_RealLocOp_form_ne
-- name    : GlobalTheory.RealLocOp.form_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:10:38.955029+00:00
-- url     : https://prove2.me/theorems/61bcc788-eff4-509e-af19-b689520cc359
-- title:
--   Real Loc Op: form ne
-- statement:
--   The Real Loc Op construction uses the form ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocalFactorRealPlaceEqHeisenbergIntegralBase.lean#L123-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocalFactorRealPlaceEqHeisenbergIntegralBase.lean#L123-L132

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_fa.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralEqOfNorms
import Definitions.hex_31.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivCompress
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_2f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumProjectorRangeAnnihilatedStatement
import Definitions.hex_35.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEuclideanCoordsHermitianCartanInvolutionStatement
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_15.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_InfAdeleTensorBijective
import Definitions.hex_9e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorVacuumEqSmulBasePointStatement
import Definitions.hex_bf.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergSmoothRapidSuperpositionTranslatesStatement
import Definitions.hex_6a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFactorRealPlaceEqHeisenbergIntegralBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealLocOp
open Matrix GlobalTheory.RealWeil
variable {O : Type} [Fintype O] [DecidableEq O] {m n : ℕ}

theorem GlobalTheory.RealLocOp.form_ne (b : O → Matrix (Fin m) (Fin m) ℂ) (a : O → Matrix (Fin n) (Fin n) ℂ) {τ τ' : O} (h : τ ≠ τ')
    (x y : Matrix (Fin m) (Fin n) ℂ) : star (atPl τ y) ⬝ᵥ blk b a *ᵥ atPl τ' x = 0 := by sorry

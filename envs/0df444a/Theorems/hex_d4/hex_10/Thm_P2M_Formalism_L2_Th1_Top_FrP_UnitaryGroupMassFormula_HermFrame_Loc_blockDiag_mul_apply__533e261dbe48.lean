-- Prove2me | Theorems.hex_d4.hex_10.Thm_P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Loc_blockDiag_mul_apply__533e261dbe48
-- name    : P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Loc_blockDiag_mul_apply__533e261dbe48
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T20:11:37.487503+00:00
-- url     : https://prove2.me/theorems/d410f0c2-44da-50b6-8cc7-d7e1fd284f5f
-- title:
--   P2 M Formalism L2 Th1 Top Fr P Unitary Group Mass Formula Herm Frame Loc block Diag mul apply  533e261dbe48: P2 M Formalism L2 Th1 Top Fr P Unitary Group Mass Formula Herm Frame Loc block Diag mul app
-- statement:
--   The P2 M Formalism L2 Th1 Top Fr P Unitary Group Mass Formula Herm Frame Loc block Diag mul apply  533e261dbe48 construction uses the P2 M Formalism L2 Th1 Top Fr P Unitary Group Mass Formula Herm Frame Loc block Diag mul apply  533e261dbe48 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/TransposeMulBlockDiagMul.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/TransposeMulBlockDiagMul.lean#L16-L20

import Definitions.hex_89.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_FrobStep
import Definitions.hex_ad.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_NormAddLeKur
import Definitions.hex_e4.hex_a6.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_TransposeMulBlockDiagMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Matrix
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Loc
open Formalism.L2.Th1.Top.FrP
variable {K : Type*} [CommRing K] {n : Type} [Fintype n] [DecidableEq n]

theorem P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Loc_blockDiag_mul_apply__533e261dbe48 {m : Type*} [Fintype m] (P : Matrix n n K) (Q : Matrix (Fin 4 × n) m K)
    (a : Fin 4) (i : n) (w : m) : (bd4 P * Q) (a, i) w = ∑ j, P i j * Q (a, j) w := by sorry

alias «Formalism».«L2».«Th1».«Top».«FrP».«UnitaryGroupMassFormula».«HermFrame».«Loc».«blockDiag_mul_apply'» := P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Loc_blockDiag_mul_apply__533e261dbe48

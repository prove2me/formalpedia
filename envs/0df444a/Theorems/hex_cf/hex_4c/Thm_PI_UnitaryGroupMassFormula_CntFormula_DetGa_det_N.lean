-- Prove2me | Theorems.hex_cf.hex_4c.Thm_PI_UnitaryGroupMassFormula_CntFormula_DetGa_det_N
-- name    : PI.UnitaryGroupMassFormula.CntFormula.DetGa.det_N
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:53:25.419956+00:00
-- url     : https://prove2.me/theorems/cf4ce498-9078-5ac6-bbe2-62ef5c8a9b6f
-- title:
--   Det Ga: det N
-- statement:
--   The Det Ga construction uses the det N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GoodRDet.lean#L34-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GoodRDet.lean#L34-L100

import Mathlib
import Definitions.hex_4c.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GzNeOfTotPos
import Definitions.hex_5a.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.DetGa
open Matrix
variable {R : Type*} [CommRing R] {k : ℕ}

theorem PI.UnitaryGroupMassFormula.CntFormula.DetGa.det_N (Z Y : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (s t : R) :
    (Matrix.fromBlocks Z (cornerM k s) (cornerM k t) Y).det =
      Z.det * Y.det - s * t * ((Z.submatrix Fin.castSucc Fin.castSucc).det *
        (Y.submatrix Fin.castSucc Fin.castSucc).det) := by sorry

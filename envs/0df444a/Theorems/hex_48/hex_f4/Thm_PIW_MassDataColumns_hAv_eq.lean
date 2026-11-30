-- Prove2me | Theorems.hex_48.hex_f4.Thm_PIW_MassDataColumns_hAv_eq
-- name    : PIW.MassDataColumns.hAv_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:56:47.093697+00:00
-- url     : https://prove2.me/theorems/48f4ddbd-edc5-5016-948e-15320d98717f
-- title:
--   Mass Data Columns: h Av eq
-- statement:
--   The Mass Data Columns construction uses the h Av eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/SecondProjMulVecZero.lean#L54-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/SecondProjMulVecZero.lean#L54-L65

import Definitions.hex_f9.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_InGMulInt
import Definitions.hex_3a.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_SecondProjMulVecZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3 MassDataIdxSteps MassDataIdxStIm MassDataIdxSpl
open scoped Matrix TensorProduct
variable {D : D7}

theorem PIW.MassDataColumns.hAv_eq (X : HidaSetting D) (p : TypX X) (A Y : GL (Fin X.B.I.n) (TpX X p)) (v : Fin X.B.I.n → TpX X p) :
    (A : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) *ᵥ
      ((((A⁻¹ * Y * A : GL (Fin X.B.I.n) (TpX X p)) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) - 1) *ᵥ v) =
      (Y : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) *ᵥ ((A : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) *ᵥ v) -
        (A : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) *ᵥ v := by sorry

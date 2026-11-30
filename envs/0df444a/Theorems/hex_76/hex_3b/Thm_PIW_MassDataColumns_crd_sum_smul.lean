-- Prove2me | Theorems.hex_76.hex_3b.Thm_PIW_MassDataColumns_crd_sum_smul
-- name    : PIW.MassDataColumns.crd_sum_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:58:55.108533+00:00
-- url     : https://prove2.me/theorems/763b7520-d5a6-557b-bdf0-53f87d468935
-- title:
--   Mass Data Columns: crd sum smul
-- statement:
--   The Mass Data Columns construction uses the crd sum smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/SecondProjMulVecZero.lean#L147-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/SecondProjMulVecZero.lean#L147-L155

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
variable (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
  (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p) (Q : GL (Idx D.R.rS D.R.k) (FpX X p))

theorem PIW.MassDataColumns.crd_sum_smul (t : Finset (Fin D.R.k)) (f : Fin D.R.k → Op X p)
    (g : Fin D.R.k → Fin X.B.I.n → TpX X p) (s : Idx D.R.rS D.R.k) :
    crd X p θ Q (∑ j ∈ t, f j • g j) s = ∑ j ∈ t, (f j : FpX X p) * crd X p θ Q (g j) s := by sorry

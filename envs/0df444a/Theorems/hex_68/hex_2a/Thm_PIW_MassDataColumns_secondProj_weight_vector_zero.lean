-- Prove2me | Theorems.hex_68.hex_2a.Thm_PIW_MassDataColumns_secondProj_weight_vector_zero
-- name    : PIW.MassDataColumns.secondProj_weight_vector_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:27:31.719128+00:00
-- url     : https://prove2.me/theorems/682acfa7-9234-50a9-a506-1a2a4e2cb6ae
-- title:
--   Mass Data Columns: second Proj weight vector zero
-- statement:
--   The Mass Data Columns construction uses the second Proj weight vector zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/SecondProjWeightVectorZero.lean#L113-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/SecondProjWeightVectorZero.lean#L113-L118

import Definitions.hex_a6.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_QtoPInvMulVec
import Definitions.hex_8e.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_SecondProjWeightVectorZero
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

theorem PIW.MassDataColumns.secondProj_weight_vector_zero (hε : θ (epsP X p) = (1, 0)) (i : Fin D.R.k) :
    pr2 θ (PI.FinKW.vecV X.B.I p.1 (X.bw i)) = 0 := by sorry

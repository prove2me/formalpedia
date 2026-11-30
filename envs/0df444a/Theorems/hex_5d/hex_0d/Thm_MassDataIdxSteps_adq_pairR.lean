-- Prove2me | Theorems.hex_5d.hex_0d.Thm_MassDataIdxSteps_adq_pairR
-- name    : MassDataIdxSteps.adq_pairR
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T17:12:03.154072+00:00
-- url     : https://prove2.me/theorems/5d0d1ea0-504c-5c35-ae28-ba103e93fa7c
-- title:
--   Mass Data Idx Steps: adq pair R
-- statement:
--   The Mass Data Idx Steps construction uses the adq pair R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsProjectionOrth.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsProjectionOrth.lean#L27-L30

import Definitions.hex_20.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_AdqHRRatV
import Definitions.hex_84.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SumKfMulZREqZero
import Definitions.hex_f9.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsProjectionOrth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl Matrix
  MassDataIdxFrA MassDataIdxAdA PIW.MassDataColumns
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
  (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p) (Q : GL (IdxD D) (FpX X p))

theorem MassDataIdxSteps.adq_pairR (hθ : IsSplitEquiv X p θ) (x y : Fin X.B.I.n → X.B.I.E) :
    crd2 X p θ Q (ratV (F := X.B.I.F) (Fv X.B.I.F p.1) x) ⬝ᵥ crd1 X p θ Q (ratV (F := X.B.I.F) (Fv X.B.I.F p.1) y) =
      (θ (inclR (FpX X p) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.hE X.B.I.cm.sig X.B.I.J x y))).1 := by sorry

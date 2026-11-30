-- Prove2me | Theorems.hex_8f.hex_cb.Thm_MassDataIdxSteps_zmod_comp
-- name    : MassDataIdxSteps.zmod_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:42:50.186591+00:00
-- url     : https://prove2.me/theorems/8fcb6156-1b4f-5655-88a5-8a27830452d5
-- title:
--   Mass Data Idx Steps: zmod comp
-- statement:
--   The Mass Data Idx Steps construction uses the zmod comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SplitLatticeBasisExists.lean#L20-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SplitLatticeBasisExists.lean#L20-L34

import Definitions.hex_be.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_PsiVHA
import Definitions.hex_7e.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_TwoPrimes
import Definitions.hex_76.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CharZeroAdicCompletion
import Definitions.hex_8e.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_SecondProjWeightVectorZero
import Definitions.hex_51.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SplitLatticeBasisExists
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
  MassDataIdxFrA MassDataIdxAdA
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
  (Q : GL (IdxD D) (FpX X p))

theorem MassDataIdxSteps.zmod_comp (hL : LatBasis X p θ (reindex₂ X p Q)) (c : X.B.I.E ⊗[X.B.I.F] Formalism.MainNotions.S.Af X.B.I.F)
    (hc : ZMod' X.B.I X.B.g c) :
    (∃ y : OvA X p, (θ (PI.FinKW.psiV X.B.I p.1 c)).1 = ((gOf p : ℕ) : FpX X p) * (y : FpX X p)) ∧
    (∃ y : OvA X p, (θ (PI.FinKW.psiV X.B.I p.1 c)).2 = ((gOf p : ℕ) : FpX X p) * (y : FpX X p)) := by sorry

-- Prove2me | Theorems.hex_54.hex_3a.Thm_PIW_MassDataColumns_ay_gen
-- name    : PIW.MassDataColumns.ay_gen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:31:03.6194+00:00
-- url     : https://prove2.me/theorems/543a8a09-7e3b-52cb-bc17-e05338b9a309
-- title:
--   Mass Data Columns: ay gen
-- statement:
--   The Mass Data Columns construction uses the ay gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/DotPTPinv.lean#L40-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/DotPTPinv.lean#L40-L60

import Definitions.hex_b6.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdaptRed
import Definitions.hex_9f.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsAdaptedColumn
import Definitions.hex_a5.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_DotPTPinv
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl
  MassDataIdxFrA MassDataIdxAdA MassDataIdxSteps Formalism.FourierDecayAlt.S3
open scoped Matrix TensorProduct
variable {D : D7}
variable (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
  (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p) (P : GL (IdxD D) (FpX X p))

theorem PIW.MassDataColumns.ay_gen (hθ : IsSplitEquiv X p θ) (hL : LatBasis X p θ (reindex₂ X p P)) (i : Fin D.R.k)
    (V : Fin X.B.I.n → TpX X p) (v0 : Formalism.L2.SG.HidaSetting.VA X.B.I)
    (hw : adqM X hb u p *ᵥ PI.FinKW.vecV X.B.I p.1 v0 ∈
      latLoc (E := X.B.I.E) p.1 (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)))
    (hd : V - adqM X hb u p *ᵥ PI.FinKW.vecV X.B.I p.1 v0 ∈ gLam X p)
    (h0 : ∃ z : OvA X p, crd2 X p θ P (PI.FinKW.vecV X.B.I p.1 v0) ⬝ᵥ
      crd1 X p θ P (PI.FinKW.vecV X.B.I p.1 (X.bw i)) = ((gOf p : ℕ) : FpX X p) * (z : FpX X p)) :
    InG X p (crd2 X p θ P V ⬝ᵥ crd1 X p θ P (adqM X hb u p *ᵥ PI.FinKW.vecV X.B.I p.1 (X.bw i))) := by sorry

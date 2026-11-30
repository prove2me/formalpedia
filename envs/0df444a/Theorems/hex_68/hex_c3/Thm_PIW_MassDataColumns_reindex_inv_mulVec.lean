-- Prove2me | Theorems.hex_68.hex_c3.Thm_PIW_MassDataColumns_reindex_inv_mulVec
-- name    : PIW.MassDataColumns.reindex_inv_mulVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:14:18.967962+00:00
-- url     : https://prove2.me/theorems/68c3c953-2475-5ca3-a867-e95669566379
-- title:
--   Mass Data Columns: reindex inv mul Vec
-- statement:
--   The Mass Data Columns construction uses the reindex inv mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/QtoPInvMulVec.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/QtoPInvMulVec.lean#L61-L68

import Definitions.hex_8d.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ThetaEpsCases
import Definitions.hex_a6.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_QtoPInvMulVec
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
variable (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
  (Q : GL (Idx D.R.rS D.R.k) (FpX X p))

theorem PIW.MassDataColumns.reindex_inv_mulVec (w : Fin X.B.I.n → FpX X p) :
    ((reindex₂ X p Q)⁻¹ : GL (Fin X.B.I.n) (FpX X p)) *ᵥ w =
      (((Q⁻¹ : GL (Idx D.R.rS D.R.k) (FpX X p)) : Matrix (Idx D.R.rS D.R.k) (Idx D.R.rS D.R.k) (FpX X p)) *ᵥ
        (w ∘ (idxEquiv X).symm)) ∘ (idxEquiv X) := by sorry

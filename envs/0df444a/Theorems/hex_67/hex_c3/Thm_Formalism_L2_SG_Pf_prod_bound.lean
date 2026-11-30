-- Prove2me | Theorems.hex_67.hex_c3.Thm_Formalism_L2_SG_Pf_prod_bound
-- name    : Formalism.L2.SG.Pf.prod_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:24:07.310614+00:00
-- url     : https://prove2.me/theorems/67c31200-ef3e-544d-b663-4a01c9890cf7
-- title:
--   Pf: prod bound
-- statement:
--   The Pf construction uses the prod bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/IUnfold.lean#L352-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/IUnfold.lean#L352-L367

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_b4.hex_02.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_ReductionTau
import Definitions.hex_4a.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_ExistsMulMulConjTransposeEqOne
import Definitions.hex_4c.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_FreeQuotientRank
import Definitions.hex_67.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_IUnfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH

theorem Formalism.L2.SG.Pf.prod_bound {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (K0 : ℝ≥0∞) (hK0 : K0 ≠ ⊤)
    (a : X.B.I.Ginf → ℝ≥0∞) (ha1 : ∀ x, a x ≤ 1) (Cf : Set X.B.I.Gf) (hμf : X.B.μf Cf ≠ ⊤) :
    ∫⁻ y, K0 * (wt X u y.1 * a y.1) * Cf.indicator 1 y.2 ∂(X.B.I.muA X.B.μf) ≤
      K0 * (∫⁻ x, wt X u x * a x ∂(Formalism.L2.SG.ProjRows.muInf X.B.I)) * X.B.μf Cf := by sorry

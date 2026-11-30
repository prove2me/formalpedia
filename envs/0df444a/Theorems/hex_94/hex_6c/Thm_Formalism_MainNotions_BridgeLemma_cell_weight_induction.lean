-- Prove2me | Theorems.hex_94.hex_6c.Thm_Formalism_MainNotions_BridgeLemma_cell_weight_induction
-- name    : Formalism.MainNotions.BridgeLemma.cell_weight_induction
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:53:39.589186+00:00
-- url     : https://prove2.me/theorems/946ce723-7819-5dff-9893-0c22ef053f77
-- title:
--   Bridge Lemma: cell weight induction
-- statement:
--   The Bridge Lemma construction uses the cell weight induction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyStatementOfItemsFourSeven.lean#L467-L561
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyStatementOfItemsFourSeven.lean#L467-L561

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Cnt MeasureTheory
open scoped ENNReal

theorem Formalism.MainNotions.BridgeLemma.cell_weight_induction (k r : ℕ) (T T' : ℝ) (δ : ℕ → ℝ) (K : ℕ) (hk : 1 ≤ k) (hK : 2 * (r + 1) + 4 ≤ K)
    (hTT : 0 ≤ T * T') (G : ℝ) (hG : 0 < G) (hGd : G = δ (r + 1) ^ 2 - T * T' * δ r ^ 2) :
    ∀ (bs : List (ℂ × ℕ)) (a : ℕ), (∀ b ∈ bs, b.1 ≠ 0 ∧ 1 ≤ b.2) → a + (bs.map Prod.snd).sum = r + 1 →
      MinorModuliChain δ a bs → 0 < δ a →
      0 < ptWeightFrom k r T T' a bs ∧
      G ^ k ≤ ptWeightFrom k r T T' a bs * δ a ^ (2 * (2 * (r + 1 - a) + k)) * max G G⁻¹ *
        (max (δ a) (δ a)⁻¹) ^ K * ((blockEndsFrom a bs).map fun l => (max (δ l) (δ l)⁻¹) ^ (2 * K)).prod := by sorry

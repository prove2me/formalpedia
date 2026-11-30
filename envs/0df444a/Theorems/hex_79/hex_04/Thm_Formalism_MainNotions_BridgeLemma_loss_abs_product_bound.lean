-- Prove2me | Theorems.hex_79.hex_04.Thm_Formalism_MainNotions_BridgeLemma_loss_abs_product_bound
-- name    : Formalism.MainNotions.BridgeLemma.loss_abs_product_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:06:47.431055+00:00
-- url     : https://prove2.me/theorems/7904ab64-b759-4c51-95d8-8e27c5f087a6
-- title:
--   Bridge Lemma: loss abs product bound
-- statement:
--   The Bridge Lemma construction uses the loss abs product bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyStatementOfItemsFourSeven.lean#L739-L780
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyStatementOfItemsFourSeven.lean#L739-L780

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Finset
variable {ι : Type}
variable [Fintype ι]

theorem Formalism.MainNotions.BridgeLemma.loss_abs_product_bound (P : Finset ι) (E : List ℕ) (G : ι → ℝ) (Dn : ι → ℕ → ℝ) (X B c1 c2 : ℝ)
    (hB : 1 ≤ B) (hX : 1 ≤ X) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hG : ∀ v, 0 < G v) (hGp : 1 ≤ ∏ v, G v) (hGX : ∏ v, max 1 (G v) ≤ X ^ 2)
    (hD : ∀ l ∈ E, ∀ v, 0 < Dn v l) (hDp : ∀ l ∈ E, 1 ≤ ∏ v, Dn v l)
    (hDX : ∀ l ∈ E, ∏ v, max 1 (Dn v l) ≤ X) :
    ∏ v ∈ P, (B * (max (G v) (G v)⁻¹) ^ c1 * (E.map (fun l => (max (Dn v l) (Dn v l)⁻¹) ^ c2)).prod) ≤
      B ^ Fintype.card ι * (X ^ 4) ^ c1 * ((X ^ 2) ^ c2) ^ E.length := by sorry

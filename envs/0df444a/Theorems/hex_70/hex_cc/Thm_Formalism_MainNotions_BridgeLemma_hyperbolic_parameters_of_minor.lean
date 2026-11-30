-- Prove2me | Theorems.hex_70.hex_cc.Thm_Formalism_MainNotions_BridgeLemma_hyperbolic_parameters_of_minor
-- name    : Formalism.MainNotions.BridgeLemma.hyperbolic_parameters_of_minor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:19:25.316652+00:00
-- url     : https://prove2.me/theorems/70cc5c5f-239a-5f6f-a7d6-e7bbd7513ba5
-- title:
--   Bridge Lemma: hyperbolic parameters of minor
-- statement:
--   The Bridge Lemma construction uses the hyperbolic parameters of minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyStatementOfItemsFourSeven.lean#L1423-L1444
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyStatementOfItemsFourSeven.lean#L1423-L1444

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Formalism.HermitianLatticeCounting.LatticeSumBounds
open scoped InnerProductSpace

theorem Formalism.MainNotions.BridgeLemma.hyperbolic_parameters_of_minor {k r : ℕ} (T T' : ℝ) (z z' : Fin (2 * r + k + 1) → ℂ) (γ : MatKR k r) (hT : 0 < T) (hT' : 0 < T')
    (hz : Tz k r z = T) (hz' : Tz k r z' = T') (hD : DminN z z' γ r ≠ 0) (hG : 0 < Gf k r z z' γ) :
    0 < shV T T' z z' γ ∧ 0 ≤ chV T T' z z' γ ∧ chV T T' z z' γ ^ 2 = shV T T' z z' γ ^ 2 + 1 ∧
      Gf k r z z' γ = T * T' * ‖DminN z z' γ r‖ ^ 2 * shV T T' z z' γ ^ 2 := by sorry

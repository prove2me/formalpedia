-- Prove2me | Theorems.hex_d5.hex_fe.Thm_Formalism_MainNotions_BridgeLemma_prod_minor_max_le_height_size
-- name    : Formalism.MainNotions.BridgeLemma.prod_minor_max_le_height_size
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:15:15.994054+00:00
-- url     : https://prove2.me/theorems/d5fe4e79-819c-5eb3-aa88-916e6f357ee9
-- title:
--   Bridge Lemma: prod minor max le height size
-- statement:
--   The Bridge Lemma construction uses the prod minor max le height size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyStatementOfItemsFourSeven.lean#L867-L875
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyStatementOfItemsFourSeven.lean#L867-L875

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Finset
variable (D : D7) (large₂ : SizeData₂ D)
variable {D}

theorem Formalism.MainNotions.BridgeLemma.prod_minor_max_le_height_size (H : ℝ) (hH : 1 ≤ H) (zs zs' : D.what₂.Tau → Fin (2 * D.R.rS + D.R.k + 1) → ℂ)
    (γs : D.what₂.Tau → MatKR D.R.k D.R.rS) (l : ℕ) :
    ∏ τ, max 1 ‖DminN (zs τ) (zs' τ) (γs τ) l‖ ≤ H ^ D.R.f * ∏ τ, sizeV H (zs τ) (zs' τ) (γs τ) := by sorry

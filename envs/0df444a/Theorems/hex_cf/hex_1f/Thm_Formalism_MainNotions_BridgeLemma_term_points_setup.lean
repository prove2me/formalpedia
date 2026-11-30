-- Prove2me | Theorems.hex_cf.hex_1f.Thm_Formalism_MainNotions_BridgeLemma_term_points_setup
-- name    : Formalism.MainNotions.BridgeLemma.term_points_setup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:23:00.531499+00:00
-- url     : https://prove2.me/theorems/cf1fad8c-2917-5790-9439-8920ae844d6e
-- title:
--   Bridge Lemma: term points setup
-- statement:
--   The Bridge Lemma construction uses the term points setup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyStatementOfItemsFourSeven.lean#L877-L931
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyStatementOfItemsFourSeven.lean#L877-L931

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

theorem Formalism.MainNotions.BridgeLemma.term_points_setup (H : ℝ) (hH : 1 ≤ H) {w w' : D.what₂.Word}
    {zs zs' : D.what₂.Tau → Fin (2 * D.R.rS + D.R.k + 1) → ℂ} {γs : D.what₂.Tau → MatKR D.R.k D.R.rS}
    {ps : D.what₂.Tau → Point ℂ (D.R.rS + 1)} (h : TermPts D w w' zs zs' γs ps) (τ₀ : D.what₂.Tau) :
    (∀ τ, 0 < Gf D.R.k D.R.rS (zs τ) (zs' τ) (γs τ)) ∧
    ∏ τ, max 1 (Gf D.R.k D.R.rS (zs τ) (zs' τ) (γs τ)) ≤
      (H ^ D.R.f * ∏ τ, sizeV H (zs τ) (zs' τ) (γs τ)) ^ 2 ∧
    (∀ l ∈ ptBlockEnds (ps τ₀), ∀ τ, 0 < ‖DminN (zs τ) (zs' τ) (γs τ) l‖) ∧
    (∀ l ∈ ptBlockEnds (ps τ₀), 1 ≤ ∏ τ, ‖DminN (zs τ) (zs' τ) (γs τ) l‖) := by sorry

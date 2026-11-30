-- Prove2me | Theorems.hex_6f.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_Top_label_term_lower
-- name    : GlobalTheory.CompanionTheory.Ar.Top.label_term_lower
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:38:26.334011+00:00
-- url     : https://prove2.me/theorems/6f4d591f-5687-57c8-a37c-2d905e79f169
-- title:
--   Top: label term lower
-- statement:
--   The Top construction uses the label term lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/TowerT2.lean#L23-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/TowerT2.lean#L23-L47

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_51.hex_70.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerIdentityAtCutoffStatement
import Definitions.hex_6c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerHeightIdentityExpansionStatement
import Definitions.hex_30.hex_85.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CutoffCoefficientsBoundStatement
import Definitions.hex_ed.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LinRootRemainderBoundStatement
import Definitions.hex_91.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HomogeneousPowerSumDecompositionStatement
import Definitions.hex_05.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagShiftTotalLinRootPowerStatement
import Definitions.hex_98.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DominantPartialSumBoundsStatement
import Definitions.hex_83.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeWeightFormula
import Definitions.hex_df.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerT2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top

theorem GlobalTheory.CompanionTheory.Ar.Top.label_term_lower {A b K C' abelian₂ n j s t a : ℝ} (hn : 0 < n) (hK : 0 ≤ K) (hC : 0 ≤ C') (hL : 0 ≤ abelian₂)
    (hA : -(K * abelian₂) ≤ A) (hflat : |j * A + n * b| ≤ C' * n * abelian₂)
    (hc0 : 0 ≤ s - j * (t / n)) (hc1 : s - j * (t / n) ≤ a) (ht : |t| ≤ a) :
    -((K + C') * abelian₂ * a) ≤ A * s + b * t := by sorry

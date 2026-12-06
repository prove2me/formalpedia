-- Prove2me | Theorems.hex_bf.hex_cf.Thm_P2M_period_ring_base_DualB_tie__B_c8a7613e0d07
-- name    : P2M_period_ring_base_DualB_tie__B_c8a7613e0d07
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:18:01.926357+00:00
-- url     : https://prove2.me/theorems/bfcf0aaf-64b9-5006-83d4-11ae3c3dfbd4
-- title:
--   P2 M period ring base Dual B tie  B c8a7613e0d07: P2 M period ring base Dual B tie  B c8a7613e0d07
-- statement:
--   The P2 M period ring base Dual B tie  B c8a7613e0d07 construction uses the P2 M period ring base Dual B tie  B c8a7613e0d07 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/TiltedDrinfeld/TieQB.lean#L25-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/TiltedDrinfeld/TieQB.lean#L25-L25

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_f2.hex_97.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_TieQB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open period_ring_base period_ring_base.DualB
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P} (T : LocTied6 l P AI)

theorem P2M_period_ring_base_DualB_tie__B_c8a7613e0d07 (g : _root_.period_ring_base.GQ l) (b : P.R.B) : T.eB (P.actQ g b) = period_ring_base.σB g (T.eB b) := by sorry

alias «period_ring_base».«DualB».«tie_σB» := P2M_period_ring_base_DualB_tie__B_c8a7613e0d07

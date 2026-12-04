-- Prove2me | Theorems.hex_8c.hex_02.Thm_GroundTheory_PAdicHodge_AnnulusRing_exists_span_eq_aeval
-- name    : GroundTheory.PAdicHodge.AnnulusRing.exists_span_eq_aeval
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T06:46:19.151319+00:00
-- url     : https://prove2.me/theorems/8c02b28b-70e5-571d-a14d-5350c239d532
-- title:
--   Annulus Ring: exists span eq aeval
-- statement:
--   The Annulus Ring construction uses the exists span eq aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaAnnulusBezout.lean#L156-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaAnnulusBezout.lean#L156-L160

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Definitions.hex_ec.hex_d1.Def_GroundTheory_PAdicHodge_RobbaPreparation
import Definitions.hex_af.hex_44.Def_GroundTheory_PAdicHodge_RobbaAnnulusBezout
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent Polynomial
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.AnnulusRing
variable {I : Set ℝ} [Fact (∃ ρ ∈ I, 0 < ρ)]
variable {α β : ℝ} [Fact (∃ ρ ∈ Set.Icc α β, 0 < ρ)]

theorem GroundTheory.PAdicHodge.AnnulusRing.exists_span_eq_aeval (hα : 0 < α) (f g : AnnulusRing K (Set.Icc α β)) :
    ∃ d : K[X], Ideal.span ({f, g} : Set (AnnulusRing K (Set.Icc α β))) =
      Ideal.span {aeval (T : AnnulusRing K (Set.Icc α β)) d} := by sorry

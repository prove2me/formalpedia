-- Prove2me | Theorems.hex_6c.hex_3a.Thm_CrystallineSemistableComparison_Onto_OmegaRestriction_lifts_nonempty
-- name    : CrystallineSemistableComparison.Onto.OmegaRestriction.lifts_nonempty
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T11:05:34.217346+00:00
-- url     : https://prove2.me/theorems/6c3a3ee3-0a53-523e-9edc-521b12f10b48
-- title:
--   Omega Restriction: lifts nonempty
-- statement:
--   The Omega Restriction construction uses the lifts nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/LiftsNonempty.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/LiftsNonempty.lean#L47-L49

import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_b8.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLawsStatement
import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.OmegaRestriction
variable {K : Type} [Field K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K))

theorem CrystallineSemistableComparison.Onto.OmegaRestriction.lifts_nonempty (V : Z.Opens) : Nonempty (Lifts q V) := by sorry

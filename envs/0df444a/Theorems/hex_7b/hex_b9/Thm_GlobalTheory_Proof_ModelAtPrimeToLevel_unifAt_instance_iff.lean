-- Prove2me | Theorems.hex_7b.hex_b9.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_unifAt_instance_iff
-- name    : GlobalTheory.Proof.ModelAtPrimeToLevel.unifAt_instance_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:18:40.339585+00:00
-- url     : https://prove2.me/theorems/7bb99440-1cd5-5d16-a680-e7bea64561ca
-- title:
--   Model At Prime To Level: unif At instance iff
-- statement:
--   The Model At Prime To Level construction uses the unif At instance iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ModelAtBare.lean#L235-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ModelAtBare.lean#L235-L244

import Mathlib
import Definitions.hex_92.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_UnifAt
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PremisesOfProper
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_28.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_UniformizationClosedSplit
import Definitions.hex_3e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ModelAtBare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ModelAtPrimeToLevel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.UniformizationClosedSplit
open scoped CategoryTheory.Obj

theorem GlobalTheory.Proof.ModelAtPrimeToLevel.unifAt_instance_iff :
    (∀ (D : D7) (T : Top D), LawsP T → ∀ j : ℕ, InR D j → UnifAt (T.Q.Xo j) T.Q.c) ↔
      PullbackSections.UnifAtIntLaSt ∧ ∀ (D : D7) (T : Top D), LawsP T → ∀ j : ℕ, InR D j → UnifAtInf (T.Q.Xo j) T.Q.c := by sorry

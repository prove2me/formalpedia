-- Prove2me | Theorems.hex_90.hex_1a.Thm_GlobalTheory_PtStringTest_str_le_str_add_two
-- name    : GlobalTheory.PtStringTest.str_le_str_add_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:46:41.338064+00:00
-- url     : https://prove2.me/theorems/901a78bf-013a-5e9a-8068-ac2a1336c24c
-- title:
--   Pt String Test: str le str add two
-- statement:
--   The Pt String Test construction uses the str le str add two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/NonGaloisSurvey/StrLeStrAddTwo.lean#L44-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/NonGaloisSurvey/StrLeStrAddTwo.lean#L44-L62

import Mathlib
import Definitions.hex_9c.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_EigenSplitStrings
import Definitions.hex_dc.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsParamDefinite
import Definitions.hex_36.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSphericalDoubleCosetLabelIffDecreasingStatement
import Definitions.hex_df.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceIdempotentVacuumHyperspecialDictionaryStatement
import Definitions.hex_be.hex_37.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_StrLeStrAddTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.EigenSplitStrings GlobalTheory.DownLift
open GlobalTheory GlobalTheory.PtStringTest
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.PtStringTest.str_le_str_add_two (q : ℕ) (z : ℂ) (n : ℕ) : str q z n ≤ str q z (n + 2) := by sorry

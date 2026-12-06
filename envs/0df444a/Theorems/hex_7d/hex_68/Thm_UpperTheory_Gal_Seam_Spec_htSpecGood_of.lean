-- Prove2me | Theorems.hex_7d.hex_68.Thm_UpperTheory_Gal_Seam_Spec_htSpecGood_of
-- name    : UpperTheory.Gal.Seam.Spec.htSpecGood_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T19:14:09.598564+00:00
-- url     : https://prove2.me/theorems/7d682ca6-42ae-5069-bc75-7ea35feaa79d
-- title:
--   Spec: ht Spec Good of
-- statement:
--   The Spec construction uses the ht Spec Good of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/SpecOf.lean#L324-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/SpecOf.lean#L324-L337

import Definitions.hex_52.hex_c5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_HodgeTateSpectral_HTSpecGood
import Definitions.hex_f6.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_SigCEq
import Definitions.hex_f3.hex_a9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_SpecOf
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
open CategoryTheory Limits AlgebraicGeometry
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Seam UpperTheory.Gal.Seam.Spec
open CrystallineSemistableComparison CrystallineSemistableComparison.HTSpecB
open GlobalTheory.HTLink

theorem UpperTheory.Gal.Seam.Spec.htSpecGood_of (hB : CrystallineSemistableComparison.Onto.HTBij) (hI : HdgIso) (hF : CrystallineSemistableComparison.Onto.EtFin) : HTSpecGood := by sorry

-- Prove2me | Theorems.hex_c2.hex_37.Thm_GlobalTheory_RowTie_split_theta_correspondence_of_local_pairings
-- name    : GlobalTheory.RowTie.split_theta_correspondence_of_local_pairings
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:58:28.934024+00:00
-- url     : https://prove2.me/theorems/c23766bf-ad6c-52a5-8067-a23e8379cf49
-- title:
--   Row Tie: split theta correspondence of local pairings
-- statement:
--   The Row Tie construction uses the split theta correspondence of local pairings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitThetaCorrespondenceOfLocalPairings.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitThetaCorrespondenceOfLocalPairings.lean#L10-L12

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_7b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitLiftOfPairLift
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitThetaCorrespondenceOfLocalPairings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.RowTie GlobalTheory.SplitRead
open GlobalTheory GlobalTheory.RowTie

theorem GlobalTheory.RowTie.split_theta_correspondence_of_local_pairings : ∀ D : D7, (∀ i, PairLift D.nd D.naut i) → Formalism.MainNotions.SumRepresentations.adm3 D := by sorry

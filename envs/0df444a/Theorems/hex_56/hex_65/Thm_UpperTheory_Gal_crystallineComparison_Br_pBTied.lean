-- Prove2me | Theorems.hex_56.hex_65.Thm_UpperTheory_Gal_crystallineComparison_Br_pBTied
-- name    : UpperTheory.Gal.crystallineComparison.Br.pBTied
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:21:26.395257+00:00
-- url     : https://prove2.me/theorems/56654238-ec5c-5dcd-88ff-76e8d3b01fdf
-- title:
--   Br: p BTied
-- statement:
--   The Br construction uses the p BTied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/BrauerTraceSplitting/PBTied.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/BrauerTraceSplitting/PBTied.lean#L76-L79

import Definitions.hex_b5.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_LocFacts
import Definitions.hex_ed.hex_1b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_BrauerTraceSplitting_LocFacts
import Definitions.hex_67.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_BrauerTraceSplitting_AwayEq
import Definitions.hex_44.hex_20.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_LocalComparison_LocTied6
import Definitions.hex_b2.hex_7f.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_TiedAInvOfTheta
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_00.hex_49.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_BrauerTraceSplitting_PBTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc CrystallineSemistableComparison UpperTheory.Ru.crystallineComparison GroundTheory.PAdicHodge
open UpperTheory UpperTheory.Gal UpperTheory.Gal.crystallineComparison UpperTheory.Gal.crystallineComparison.Br
variable {l : ℕ} [Fact l.Prime]

theorem UpperTheory.Gal.crystallineComparison.Br.pBTied : PBTied := by sorry

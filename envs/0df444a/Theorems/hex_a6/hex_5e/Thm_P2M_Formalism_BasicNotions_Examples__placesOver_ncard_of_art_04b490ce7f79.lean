-- Prove2me | Theorems.hex_a6.hex_5e.Thm_P2M_Formalism_BasicNotions_Examples__placesOver_ncard_of_art_04b490ce7f79
-- name    : P2M_Formalism_BasicNotions_Examples__placesOver_ncard_of_art_04b490ce7f79
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:05:32.767151+00:00
-- url     : https://prove2.me/theorems/a65e6530-2843-53ef-9a36-26e1fe2e67ce
-- title:
--   P2 M Formalism Basic Notions Examples  places Over ncard of art 04b490ce7f79: P2 M Formalism Basic Notions Examples  places Over ncard of art 04b490ce7f79
-- statement:
--   The P2 M Formalism Basic Notions Examples  places Over ncard of art 04b490ce7f79 construction uses the P2 M Formalism Basic Notions Examples  places Over ncard of art 04b490ce7f79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlacesOverNcardOfSplitInj.lean#L641-L646
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlacesOverNcardOfSplitInj.lean#L641-L646

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_01.hex_75.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_LdataNonempty
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {R : Ranks} (H : Host R)

theorem P2M_Formalism_BasicNotions_Examples__placesOver_ncard_of_art_04b490ce7f79 (p : ℕ) [hp : Fact p.Prime] (hpN : p.Coprime H.condN)
    (hart : H.art (ZMod.unitOfCoprime p hpN) = 1) :
    (placesOver H.E p).ncard = Module.finrank ℚ H.E := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«placesOver_ncard_of_art» := P2M_Formalism_BasicNotions_Examples__placesOver_ncard_of_art_04b490ce7f79

-- Prove2me | Theorems.hex_7a.hex_03.Thm_P2M_Formalism_BasicNotions_Examples__g_split_of_db204bf4130a
-- name    : P2M_Formalism_BasicNotions_Examples__g_split_of_db204bf4130a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:05:30.478147+00:00
-- url     : https://prove2.me/theorems/7a031f1f-90b5-54e3-b7ab-c7025349db21
-- title:
--   P2 M Formalism Basic Notions Examples  g split of db204bf4130a: P2 M Formalism Basic Notions Examples  g split of db204bf4130a
-- statement:
--   The P2 M Formalism Basic Notions Examples  g split of db204bf4130a construction uses the P2 M Formalism Basic Notions Examples  g split of db204bf4130a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlacesOverNcardOfSplitInj.lean#L684-L688
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlacesOverNcardOfSplitInj.lean#L684-L688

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

theorem P2M_Formalism_BasicNotions_Examples__g_split_of_db204bf4130a (hg : ∀ k, H.g k % H.condN = 1) :
    ∀ k, (placesOver H.E (H.g k)).ncard = Module.finrank ℚ H.E := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«g_split_of» := P2M_Formalism_BasicNotions_Examples__g_split_of_db204bf4130a

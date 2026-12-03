-- Prove2me | Theorems.hex_6c.hex_22.Thm_P2M_Formalism_BasicNotions_Examples__example_goodZ_compatibility_67fcfbd14d56
-- name    : P2M_Formalism_BasicNotions_Examples__example_goodZ_compatibility_67fcfbd14d56
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:05:37.773209+00:00
-- url     : https://prove2.me/theorems/6c228a66-0d9c-565a-8e73-bf77feb21e4c
-- title:
--   P2 M Formalism Basic Notions Examples  example good Z compatibility 67fcfbd14d56: P2 M Formalism Basic Notions Examples  example good Z compatibility 67fcfbd14d56
-- statement:
--   The P2 M Formalism Basic Notions Examples  example good Z compatibility 67fcfbd14d56 construction uses the P2 M Formalism Basic Notions Examples  example good Z compatibility 67fcfbd14d56 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlacesOverNcardOfSplitInj.lean#L782-L785
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlacesOverNcardOfSplitInj.lean#L782-L785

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

theorem P2M_Formalism_BasicNotions_Examples__example_goodZ_compatibility_67fcfbd14d56 (what₂ : Rows.Data R) (h : NHyp H what₂) :
    ∀ i x, x ∈ (ndToy H what₂ h).Zgood i ↔
      x ∈ Formalism.MainNotions.N.ZgoodN (ndToy H what₂ h) (nautToy H what₂ h) i := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«example_goodZ_compatibility» := P2M_Formalism_BasicNotions_Examples__example_goodZ_compatibility_67fcfbd14d56

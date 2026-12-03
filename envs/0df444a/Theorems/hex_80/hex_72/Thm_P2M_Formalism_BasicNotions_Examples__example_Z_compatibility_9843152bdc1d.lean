-- Prove2me | Theorems.hex_80.hex_72.Thm_P2M_Formalism_BasicNotions_Examples__example_Z_compatibility_9843152bdc1d
-- name    : P2M_Formalism_BasicNotions_Examples__example_Z_compatibility_9843152bdc1d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:05:34.083957+00:00
-- url     : https://prove2.me/theorems/8072b3c1-edc9-5cc2-8290-57a24ca0fb2e
-- title:
--   P2 M Formalism Basic Notions Examples  example Z compatibility 9843152bdc1d: P2 M Formalism Basic Notions Examples  example Z compatibility 9843152bdc1d
-- statement:
--   The P2 M Formalism Basic Notions Examples  example Z compatibility 9843152bdc1d construction uses the P2 M Formalism Basic Notions Examples  example Z compatibility 9843152bdc1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlacesOverNcardOfSplitInj.lean#L778-L780
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlacesOverNcardOfSplitInj.lean#L778-L780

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

theorem P2M_Formalism_BasicNotions_Examples__example_Z_compatibility_9843152bdc1d (what₂ : Rows.Data R) (h : NHyp H what₂) :
    ∀ i x, x ∈ (ndToy H what₂ h).Z i ↔ x ∈ Formalism.MainNotions.N.ZN (ndToy H what₂ h) (nautToy H what₂ h) i := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«example_Z_compatibility» := P2M_Formalism_BasicNotions_Examples__example_Z_compatibility_9843152bdc1d

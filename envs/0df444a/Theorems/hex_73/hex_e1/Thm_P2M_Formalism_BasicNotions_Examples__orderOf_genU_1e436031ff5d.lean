-- Prove2me | Theorems.hex_73.hex_e1.Thm_P2M_Formalism_BasicNotions_Examples__orderOf_genU_1e436031ff5d
-- name    : P2M_Formalism_BasicNotions_Examples__orderOf_genU_1e436031ff5d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:05:29.268558+00:00
-- url     : https://prove2.me/theorems/73e1a0b5-c2b1-5a19-8a7f-a3f53d361830
-- title:
--   P2 M Formalism Basic Notions Examples  order Of gen U 1e436031ff5d: P2 M Formalism Basic Notions Examples  order Of gen U 1e436031ff5d
-- statement:
--   The P2 M Formalism Basic Notions Examples  order Of gen U 1e436031ff5d construction uses the P2 M Formalism Basic Notions Examples  order Of gen U 1e436031ff5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlacesOverNcardOfSplitInj.lean#L58-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlacesOverNcardOfSplitInj.lean#L58-L58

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

theorem P2M_Formalism_BasicNotions_Examples__orderOf_genU_1e436031ff5d (k : Fin 2) : orderOf (genU H k) = H.g k - 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«orderOf_genU» := P2M_Formalism_BasicNotions_Examples__orderOf_genU_1e436031ff5d

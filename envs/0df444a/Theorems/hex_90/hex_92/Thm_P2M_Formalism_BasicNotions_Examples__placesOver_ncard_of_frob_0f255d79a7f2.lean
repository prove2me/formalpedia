-- Prove2me | Theorems.hex_90.hex_92.Thm_P2M_Formalism_BasicNotions_Examples__placesOver_ncard_of_frob_0f255d79a7f2
-- name    : P2M_Formalism_BasicNotions_Examples__placesOver_ncard_of_frob_0f255d79a7f2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:05:32.087134+00:00
-- url     : https://prove2.me/theorems/90924a4f-d4df-5204-8cbe-55bc8c439d6a
-- title:
--   P2 M Formalism Basic Notions Examples  places Over ncard of frob 0f255d79a7f2: P2 M Formalism Basic Notions Examples  places Over ncard of frob 0f255d79a7f2
-- statement:
--   The P2 M Formalism Basic Notions Examples  places Over ncard of frob 0f255d79a7f2 construction uses the P2 M Formalism Basic Notions Examples  places Over ncard of frob 0f255d79a7f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlacesOverNcardOfSplitInj.lean#L548-L639
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlacesOverNcardOfSplitInj.lean#L548-L639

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
open Ideal Polynomial

theorem P2M_Formalism_BasicNotions_Examples__placesOver_ncard_of_frob_0f255d79a7f2 (p : ℕ) [hp : Fact p.Prime] (hpN : ¬ p ∣ H.condN)
    (hF : ∀ (P : Ideal (𝓞 H.E)) [P.IsPrime] [P.LiesOver (span {(p : ℤ)})] (σ : H.E ≃ₐ[ℚ] H.E),
      IsArithFrobAt ℤ σ P → H.galE σ = 1) :
    (placesOver H.E p).ncard = Module.finrank ℚ H.E := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«placesOver_ncard_of_frob» := P2M_Formalism_BasicNotions_Examples__placesOver_ncard_of_frob_0f255d79a7f2

-- Prove2me | Theorems.hex_5f.hex_b4.Thm_GlobalTheory_IndEtaleLoc_isIndEtale_of_isLocalization
-- name    : GlobalTheory.IndEtaleLoc.isIndEtale_of_isLocalization
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:02:18.925221+00:00
-- url     : https://prove2.me/theorems/5fb4d87a-9f4f-419c-ac55-976433a82ad1
-- title:
--   Ind Etale Loc: is Ind Etale of is Localization
-- statement:
--   The Ind Etale Loc construction uses the is Ind Etale of is Localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsIndEtaleOfIsLocalization.lean#L225-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsIndEtaleOfIsLocalization.lean#L225-L242

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_e7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIndEtaleOfIsLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
noncomputable section
open GlobalTheory GlobalTheory.IndEtaleLoc

theorem GlobalTheory.IndEtaleLoc.isIndEtale_of_isLocalization : ∀ (R S S' : Type) [CommRing R] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S'] (M : Submonoid S)
    [IsLocalization M S'], GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale (algebraMap R S) →
      GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale (algebraMap R S') := by sorry

-- Prove2me | Theorems.hex_cd.hex_41.Thm_DiscreteGroups_sglob_DzType_Kon_norm_fo_le
-- name    : DiscreteGroups.sglob.DzType.Kon.norm_fo_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:00:26.434795+00:00
-- url     : https://prove2.me/theorems/cd415d81-885c-5c73-b9fc-0a606d4205d0
-- title:
--   Kon: norm fo le
-- statement:
--   The Kon construction uses the norm fo le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzKOrb.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzKOrb.lean#L34-L37

import Mathlib
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_eb.hex_de.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKOrb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.GLq GlobalTheory.Published
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Kon
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem DiscreteGroups.sglob.DzType.Kon.norm_fo_le (g n : ℕ) (θ : Kˣ →* ℂˣ) (z : Kˣ) : ‖fo g n θ z‖ ≤ n := by sorry

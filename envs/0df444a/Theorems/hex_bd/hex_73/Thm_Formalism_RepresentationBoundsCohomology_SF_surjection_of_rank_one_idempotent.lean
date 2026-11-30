-- Prove2me | Theorems.hex_bd.hex_73.Thm_Formalism_RepresentationBoundsCohomology_SF_surjection_of_rank_one_idempotent
-- name    : Formalism.RepresentationBoundsCohomology.SF.surjection_of_rank_one_idempotent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:49:05.291967+00:00
-- url     : https://prove2.me/theorems/bd7358ca-1523-42f5-b3a3-a5a4f01b4c56
-- title:
--   SF: surjection of rank one idempotent
-- statement:
--   The SF construction uses the surjection of rank one idempotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/RealDisplayProofs/SurjectionOfRankOneIdempotent.lean#L93-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/RealDisplayProofs/SurjectionOfRankOneIdempotent.lean#L93-L173

import Definitions.hex_15.hex_fc.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_SurjectionRankOneIdempotent
import Definitions.hex_50.hex_81.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_Normal
import Definitions.hex_ab.hex_65.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_SurjectionOfRankOneIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF
open Formalism.NG Formalism.RepresentationBoundsCohomology.ringDataObjects

theorem Formalism.RepresentationBoundsCohomology.SF.surjection_of_rank_one_idempotent (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (A : Type) [Ring A]
    (n : Type) [Fintype n] [DecidableEq n] (ρ : A →+* Matrix n n O) (e₁ : A)
    (hsurj : Function.Surjective ρ) (he : e₁ * e₁ = e₁)
    (hrk : ((ρ e₁).map (algebraMap O (FractionRing O))).rank = 1) : SurjectionRankOneIdempotent O A n ρ e₁ := by sorry

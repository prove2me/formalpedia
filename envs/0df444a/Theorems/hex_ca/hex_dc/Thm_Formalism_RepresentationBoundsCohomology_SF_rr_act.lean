-- Prove2me | Theorems.hex_ca.hex_dc.Thm_Formalism_RepresentationBoundsCohomology_SF_rr_act
-- name    : Formalism.RepresentationBoundsCohomology.SF.rr_act
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:09:48.192155+00:00
-- url     : https://prove2.me/theorems/cadc019a-7a60-5ec4-b82b-f22c4c64a5d9
-- title:
--   SF: rr act
-- statement:
--   The SF construction uses the rr act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/RealDisplayProofs/IdempotentRankOneAtPoint.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/RealDisplayProofs/IdempotentRankOneAtPoint.lean#L31-L34

import Definitions.hex_09.hex_54.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_ChainWithExtensionOfSplit
import Definitions.hex_ab.hex_65.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_SurjectionOfRankOneIdempotent
import Definitions.hex_51.hex_ee.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_IdempotentRankOneAtPoint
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
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.ringDataObjects
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {X d G : Type}
  [Fintype d] [DecidableEq d] [Group G] {t : ℕ} {bl : d → Fin (t + 1)} {T : Subalgebra O (X → O)}
  {r₀ : G →* (X → Matrix d d O)} {π : X} {χ₁ ε : G →* Oˣ} {g₀ : G} {eB e₁ s : X → Matrix d d O}
  {D : RingData O X d G t bl}

theorem Formalism.RepresentationBoundsCohomology.SF.rr_act (hD : RingDef O T r₀ π χ₁ ε g₀ eB e₁ s D) (c : Fin (t + 1)) (i : ℕ) (hi : i < t)
    (m : blockRestrictedRepresentationType bl D.ρk c) : D.rr i • m = ((χ₁ g₀ : O) * (((ε g₀)⁻¹ ^ i : Oˣ) : O)) • m := by sorry

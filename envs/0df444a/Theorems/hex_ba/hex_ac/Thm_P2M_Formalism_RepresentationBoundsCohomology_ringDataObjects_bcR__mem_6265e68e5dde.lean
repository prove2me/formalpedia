-- Prove2me | Theorems.hex_ba.hex_ac.Thm_P2M_Formalism_RepresentationBoundsCohomology_ringDataObjects_bcR__mem_6265e68e5dde
-- name    : P2M_Formalism_RepresentationBoundsCohomology_ringDataObjects_bcR__mem_6265e68e5dde
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:44:00.775827+00:00
-- url     : https://prove2.me/theorems/baacba1b-bb71-5630-b8fb-12de7fb26aff
-- title:
--   P2 M Formalism Representation Bounds Cohomology ring Data Objects bc R  mem 6265e68e5dde: P2 M Formalism Representation Bounds Cohomology ring Data Objects bc R  mem 6265e68e5dde
-- statement:
--   The P2 M Formalism Representation Bounds Cohomology ring Data Objects bc R  mem 6265e68e5dde construction uses the P2 M Formalism Representation Bounds Cohomology ring Data Objects bc R  mem 6265e68e5dde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/ExistsSigma.lean#L151-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/ExistsSigma.lean#L151-L175

import Definitions.hex_d2.hex_fb.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_LemmaFiveThreeAnyResidueField
import Definitions.hex_6c.hex_5d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_AbsIrrOfSpan
import Definitions.hex_38.hex_9e.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_ExistsSigma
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
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR
variable {O O' : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] [Algebra O O'] {X d G : Type} [Fintype d] [DecidableEq d] [Group G] {t : ℕ}
  {bl : d → Fin (t + 1)} {T : Subalgebra O (X → O)} {r : G →* (X → Matrix d d O)} {π : X}
  {χ₁ ε : G →* Oˣ} {g₀ : G} {eB e₁ s : X → Matrix d d O} {D : RingData O X d G t bl}
  {D' : RingData O' X d G t bl}

theorem P2M_Formalism_RepresentationBoundsCohomology_ringDataObjects_bcR__mem_6265e68e5dde (hD : RingDef O T r π χ₁ ε g₀ eB e₁ s D)
    (hD' : RingDef O' (bcT O' T) (bcR O' r) π (bcChar O' χ₁) (bcChar O' ε) g₀ (bcM O' eB) (bcM O' e₁)
      (bcM O' s) D') (σ : D'.X' → D.X') (hσ1 : ∀ y', D.p (σ y') = D'.p y')
    (hσ2 : ∀ y' i, i < t →
      algebraMap O O' ((D.rr i : D.X' → O) (σ y')) = (D'.rr i : D'.X' → O') y')
    (κ : FractionRing O →+* FractionRing O')
    (hκ : ∀ y, κ (algebraMap O (FractionRing O) y) = algebraMap O' (FractionRing O') (algebraMap O O' y))
    {a : D.X' → Matrix d d (FractionRing O)} (ha : a ∈ D.R') :
    (fun y' => (a (σ y')).map κ) ∈ D'.R' := by sorry

alias «Formalism».«RepresentationBoundsCohomology».«ringDataObjects».«bcR'_mem» := P2M_Formalism_RepresentationBoundsCohomology_ringDataObjects_bcR__mem_6265e68e5dde

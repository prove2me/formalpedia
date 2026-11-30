-- Prove2me | Theorems.hex_d7.hex_0d.Thm_P2M_Formalism_RepresentationBoundsCohomology_ringDataObjects_bcT__mem_50eaa6b8d801
-- name    : P2M_Formalism_RepresentationBoundsCohomology_ringDataObjects_bcT__mem_50eaa6b8d801
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:42:38.712211+00:00
-- url     : https://prove2.me/theorems/d70d752f-86f7-4e83-9558-90d538414201
-- title:
--   P2 M Formalism Representation Bounds Cohomology ring Data Objects bc T  mem 50eaa6b8d801: P2 M Formalism Representation Bounds Cohomology ring Data Objects bc T  mem 50eaa6b8d801
-- statement:
--   The P2 M Formalism Representation Bounds Cohomology ring Data Objects bc T  mem 50eaa6b8d801 construction uses the P2 M Formalism Representation Bounds Cohomology ring Data Objects bc T  mem 50eaa6b8d801 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/ExistsSigma.lean#L119-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/ExistsSigma.lean#L119-L149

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

theorem P2M_Formalism_RepresentationBoundsCohomology_ringDataObjects_bcT__mem_50eaa6b8d801 (hD : RingDef O T r π χ₁ ε g₀ eB e₁ s D)
    (hD' : RingDef O' (bcT O' T) (bcR O' r) π (bcChar O' χ₁) (bcChar O' ε) g₀ (bcM O' eB) (bcM O' e₁)
      (bcM O' s) D') (σ : D'.X' → D.X') (hσ1 : ∀ y', D.p (σ y') = D'.p y')
    (hσ2 : ∀ y' i, i < t →
      algebraMap O O' ((D.rr i : D.X' → O) (σ y')) = (D'.rr i : D'.X' → O') y')
    {f : D.X' → O} (hf : f ∈ D.T') : (fun y' => algebraMap O O' (f (σ y'))) ∈ D'.T' := by sorry

alias «Formalism».«RepresentationBoundsCohomology».«ringDataObjects».«bcT'_mem» := P2M_Formalism_RepresentationBoundsCohomology_ringDataObjects_bcT__mem_50eaa6b8d801

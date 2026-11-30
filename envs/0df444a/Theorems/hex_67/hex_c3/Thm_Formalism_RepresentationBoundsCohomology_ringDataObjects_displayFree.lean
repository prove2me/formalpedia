-- Prove2me | Theorems.hex_67.hex_c3.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_displayFree
-- name    : Formalism.RepresentationBoundsCohomology.ringDataObjects.displayFree
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:32:59.673967+00:00
-- url     : https://prove2.me/theorems/67c354fd-5d23-405c-9b0e-5e9ad881cf3b
-- title:
--   ring Data Objects: display Free
-- statement:
--   The ring Data Objects construction uses the display Free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/CompositeOfChainHolds.lean#L60-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/CompositeOfChainHolds.lean#L60-L80

import Definitions.hex_45.hex_71.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_TopLengthBoundViaSplitting
import Definitions.hex_0a.hex_29.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_LemmaFiveThreeExtensionOfModule
import Definitions.hex_8f.hex_63.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_CompositeOfChainHolds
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

theorem Formalism.RepresentationBoundsCohomology.ringDataObjects.displayFree (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (X : Type) [Fintype X]
    (T : Subalgebra O (X → O)) (d : Type) [Fintype d] [DecidableEq d] (G : Type) [Group G]
    (r₀ : G →* (X → Matrix d d O)) (π : X) (t : ℕ) (ht : 1 ≤ t) (bl : d → Fin (t + 1)) (χ₁ ε : G →* Oˣ)
    (hP : PrimHyp O T r₀ π bl χ₁ ε)
    (hA : AbsIrr (fun g => ((r₀ g π).toSquareBlock bl 0).map (IsLocalRing.residue O)))
    (eB e₁ : X → Matrix d d O) (hI : IdemHyp O T r₀ π bl eB e₁) (g₀ : G) (s : X → Matrix d d O)
    (hX : DistinctEigenvalueCornerPerturbation O T r₀ π t g₀ eB s) (D : RingData O X d G t bl)
    (hD : RingDef O T r₀ π χ₁ ε g₀ eB e₁ s D) [IsNoetherian D.R' D.R']
    [∀ x', IsScalarTower D.T' D.R' (EvalSp O d D.R' x')] [∀ k, SMulCommClass D.R' O (blockRestrictedRepresentationType bl D.ρk k)]
    [∀ k, IsScalarTower D.T' D.R' (blockRestrictedRepresentationType bl D.ρk k)] [∀ k, IsScalarTower O D.R' (blockRestrictedRepresentationType bl D.ρk k)]
    (hT : D.Top T ht) (Z : Set X) :
    LocalToDisplayFree O X D.X' T Z D.p d D.R' D.T' G D.r D.χ D.E D.e₁ D.δ D.π' t ht bl D.ρk D.δO := by sorry

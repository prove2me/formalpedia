-- Prove2me | Theorems.hex_cd.hex_a4.Thm_GlobalTheory_PlaceProducts_mulVec_loc
-- name    : GlobalTheory.PlaceProducts.mulVec_loc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:15:52.637282+00:00
-- url     : https://prove2.me/theorems/cda46464-7f17-5b30-8228-2d10380ae9a5
-- title:
--   Place Products: mul Vec loc
-- statement:
--   The Place Products construction uses the mul Vec loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsPlaceStabilizerPartialProductsFiniteSet.lean#L207-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsPlaceStabilizerPartialProductsFiniteSet.lean#L207-L211

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_66.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPlaceStabilizerPartialProductsFiniteSet
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.PlaceProducts
open Classical Matrix
set_option synthInstance.maxHeartbeats 400000
variable {D : D7}

theorem GlobalTheory.PlaceProducts.mulVec_loc {S : HSp D} (K : Matrix (Fin S.rank) (Fin S.rank) (AE D)) {v : Pl D} {z : Fin S.rank → AE D}
    (hz : ∀ i, z i ∈ idAt D (· = v)) : locM (pe D v) K *ᵥ z = K *ᵥ z := by sorry

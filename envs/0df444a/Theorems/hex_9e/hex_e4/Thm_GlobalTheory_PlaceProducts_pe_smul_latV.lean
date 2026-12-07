-- Prove2me | Theorems.hex_9e.hex_e4.Thm_GlobalTheory_PlaceProducts_pe_smul_latV
-- name    : GlobalTheory.PlaceProducts.pe_smul_latV
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:15:27.058074+00:00
-- url     : https://prove2.me/theorems/9ee479d4-9d8c-570c-9615-47736a72da21
-- title:
--   Place Products: pe smul lat V
-- statement:
--   The Place Products construction uses the pe smul lat V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsPlaceStabilizerPartialProductsFiniteSet.lean#L182-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsPlaceStabilizerPartialProductsFiniteSet.lean#L182-L199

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

theorem GlobalTheory.PlaceProducts.pe_smul_latV (S : HSp D) (L : Lat S) (P : Pl D → Prop) (v : Pl D) {y : Fin S.rank → AE D}
    (hy : y ∈ latV S L P) : pe D v • y ∈ latV S L (· = v) := by sorry

-- Prove2me | Theorems.hex_69.hex_d4.Thm_GlobalTheory_HilbAff_exists_basic_nhd
-- name    : GlobalTheory.HilbAff.exists_basic_nhd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:01:18.690135+00:00
-- url     : https://prove2.me/theorems/69d40e6d-4df4-559c-905b-1d8f3fcfe42b
-- title:
--   Hilb Aff: exists basic nhd
-- statement:
--   The Hilb Aff construction uses the exists basic nhd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineHilbertChartBasicNeighbourhood.lean#L15-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineHilbertChartBasicNeighbourhood.lean#L15-L36

import Mathlib
import Definitions.hex_da.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasicIff
import Definitions.hex_07.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertCoordinateMapBasicOpenBijectiveStatement
import Definitions.hex_56.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertCoordinateMapBijectiveOfLeAffineStatement
import Definitions.hex_03.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertCoordinateMapRestrictBijectiveStatement
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSectionsFiniteFlatStatement
import Definitions.hex_ac.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSectionsRankAtStalkStatement
import Definitions.hex_2b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSectionsBasisSpanEqTopStatement
import Definitions.hex_7c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingBijectiveLocalizedModuleMapOfRankStatement
import Definitions.hex_f2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineHilbertChartBasicNeighbourhood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GlobalTheory GlobalTheory.HilbAff

theorem GlobalTheory.HilbAff.exists_basic_nhd : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (N r : ℕ) (e : Module.Basis (Fin N) A B) (Z : Scheme.{0}) (y : (GlobalTheory.HilbAff.functor A B r).obj (op Z)) (z : Z), ∃ (σ : Fin r ↪ Fin N) (U : Z.Opens), z ∈ U ∧ GlobalTheory.HilbAff.Basic A B e σ ((GlobalTheory.HilbAff.functor A B r).map U.ι.op y) := by sorry

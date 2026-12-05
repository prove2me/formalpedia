-- Prove2me | Theorems.hex_75.hex_9b.Thm_GlobalTheory_Mem_LatGood_values_isLattice
-- name    : GlobalTheory.Mem.LatGood.values_isLattice
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:48:51.218634+00:00
-- url     : https://prove2.me/theorems/759bbc6e-11b8-5938-9ead-c32d60bc5361
-- title:
--   Lat Good: values is Lattice
-- statement:
--   The Lat Good construction uses the values is Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightLawGoodOfFieldEmbedding.lean#L121-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightLawGoodOfFieldEmbedding.lean#L121-L147

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_8d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasRatBasisOfAct
import Definitions.hex_33.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefActionReprMemSubfield
import Definitions.hex_37.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NablaDeltaOperatorLatticePreserved
import Definitions.hex_4a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualLatticeIsLatticeAndHermitianDual
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeExtensionAlongFieldEmbeddingDuals
import Definitions.hex_8f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroSmulMemAlt
import Definitions.hex_9e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightLawGoodOfFieldEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Formalism.DivisionValues
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LatGood
variable {K : Type} [Field K] [NumberField K] [StarRing K] (C : CSD K)

theorem GlobalTheory.Mem.LatGood.values_isLattice (M : C.Cl → Submodule (𝓞 K) C.V) (hM : ∀ c, Submodule.IsLattice K (M c))
    (L : Submodule (𝓞 K) C.Forms) (hL : ∀ x, x ∈ L ↔ ∀ c, x.1 c ∈ M c) :
    L.FG ∧ Submodule.span K (L : Set C.Forms) = ⊤ := by sorry

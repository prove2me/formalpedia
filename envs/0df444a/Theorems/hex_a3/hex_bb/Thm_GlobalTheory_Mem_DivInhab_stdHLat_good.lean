-- Prove2me | Theorems.hex_a3.hex_bb.Thm_GlobalTheory_Mem_DivInhab_stdHLat_good
-- name    : GlobalTheory.Mem.DivInhab.stdHLat_good
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:49:42.512628+00:00
-- url     : https://prove2.me/theorems/a3bbcf59-c377-5183-b284-ecd3494d1276
-- title:
--   Div Inhab: std HLat good
-- statement:
--   The Div Inhab construction uses the std HLat good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeEmbeddingMemUnitGroup.lean#L222-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeEmbeddingMemUnitGroup.lean#L222-L226

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Definitions.hex_22.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeEmbeddingMemUnitGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivInhab
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem GlobalTheory.Mem.DivInhab.stdHLat_good (n : ℕ) :
    (ProvRowSide.stdHLat K n (Submodule.span (𝓞 K) (Set.range (Pi.basisFun K (Fin n))))).Good := by sorry

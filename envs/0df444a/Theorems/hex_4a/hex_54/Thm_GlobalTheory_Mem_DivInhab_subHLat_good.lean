-- Prove2me | Theorems.hex_4a.hex_54.Thm_GlobalTheory_Mem_DivInhab_subHLat_good
-- name    : GlobalTheory.Mem.DivInhab.subHLat_good
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:49:43.061268+00:00
-- url     : https://prove2.me/theorems/4a54560e-9a19-57d7-827c-2f7f26ce1e6b
-- title:
--   Div Inhab: sub HLat good
-- statement:
--   The Div Inhab construction uses the sub HLat good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeEmbeddingMemUnitGroup.lean#L201-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeEmbeddingMemUnitGroup.lean#L201-L220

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

theorem GlobalTheory.Mem.DivInhab.subHLat_good (A : HLat K) (hA : A.Good) (U : Submodule K A.V) {d : ℕ} (c : Module.Basis (Fin d) K U)
    (Y : InfinitePlace K → Matrix (Fin d) (Fin d) ℂ) (hY : ∀ v, IsUnit (Y v).det) : (subHLat A U c Y).Good := by sorry

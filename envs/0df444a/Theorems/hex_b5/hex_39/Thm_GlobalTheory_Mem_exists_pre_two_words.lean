-- Prove2me | Theorems.hex_b5.hex_39.Thm_GlobalTheory_Mem_exists_pre_two_words
-- name    : GlobalTheory.Mem.exists_pre_two_words
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:12:33.156481+00:00
-- url     : https://prove2.me/theorems/b5394f20-82b3-56c2-887a-a9c1e7673398
-- title:
--   Mem: exists pre two words
-- statement:
--   The Mem construction uses the exists pre two words property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNatBoundPre.lean#L29-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNatBoundPre.lean#L29-L135

import Mathlib
import Definitions.hex_35.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DuStarPos
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_b2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHostCongruencePrimesStatement
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelCharactersLargeStatement
import Definitions.hex_33.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiagSpacesOfCh
import Definitions.hex_13.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHarishChandraWeightsStatement
import Definitions.hex_0a.hex_3b.Def_Development_AutomorphicArithmetic_WeightCongruences_IsRootOfIntegral
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatBoundPre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem

theorem GlobalTheory.Mem.exists_pre_two_words : ∃ B : Pre, Nonempty (PreX B) ∧ 2 ≤ Fintype.card B.Word ∧ B.host.TT.Nonempty ∧ (letI := B.host.cmStar; DiagSpaces B.sp ∧ ∀ j, B.sp.Vneg j = false) ∧ (∃ (Del : ℚ) (letter : B.Word → Fin (B.R.k - 2) → Bool), 0 < Del ∧ Function.Injective letter ∧ (∀ w τ (l : ℕ) (h : l + 1 < B.R.k - 1), (B.hcW w τ).v ⟨l, by omega⟩ - (B.hcW w τ).v ⟨l + 1, h⟩ = 4 * Del) ∧ ∀ w τ (l : ℕ) (h : l < B.R.k - 2), (B.hcW w τ).u ⟨l + 1, by omega⟩ = (B.hcW w τ).v ⟨l, by omega⟩ - 1 / 2 - (if letter w ⟨l, h⟩ then Del else 0)) := by sorry

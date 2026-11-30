-- Prove2me | Theorems.hex_50.hex_60.Thm_GlobalTheory_T_block_mulVec_decomposition_map_of_decomposition
-- name    : GlobalTheory.T.block_mulVec_decomposition_map_of_decomposition
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:18:17.977991+00:00
-- url     : https://prove2.me/theorems/5060e514-be82-5e81-ae6a-43ae81b3f65c
-- title:
--   T: block mul Vec decomposition map of decomposition
-- statement:
--   The T construction uses the block mul Vec decomposition map of decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlockDecompositionBaseChangeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlockDecompositionBaseChangeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_23.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDecompositionBaseChange
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_24.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDecompositionBaseChangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.block_mulVec_decomposition_map_of_decomposition : ∀ {K L : Type} [Field K] [Field L] (φ : K →+* L) {n r t : ℕ} (e : (Fin n → K) ≃ₗ[K] ((Fin r → K) × (Fin t → K))), ∃ e' : (Fin n → L) ≃ₗ[L] ((Fin r → L) × (Fin t → L)), ∀ (M : Matrix (Fin n) (Fin n) K) (P : Matrix (Fin r) (Fin r) K) (d : Fin t → K), (∀ u, e (M.mulVec u) = (P.mulVec (e u).1, fun c => d c * (e u).2 c)) → ∀ u, e' ((M.map φ).mulVec u) = ((P.map φ).mulVec (e' u).1, fun c => φ (d c) * (e' u).2 c) := by sorry

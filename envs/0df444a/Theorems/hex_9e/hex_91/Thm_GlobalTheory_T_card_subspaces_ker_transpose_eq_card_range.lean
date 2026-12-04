-- Prove2me | Theorems.hex_9e.hex_91.Thm_GlobalTheory_T_card_subspaces_ker_transpose_eq_card_range
-- name    : GlobalTheory.T.card_subspaces_ker_transpose_eq_card_range
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:29:26.221164+00:00
-- url     : https://prove2.me/theorems/9e91bcfc-39e7-5fb8-8b2a-d663ad2ad1ce
-- title:
--   T: card subspaces ker transpose eq card range
-- statement:
--   The T construction uses the card subspaces ker transpose eq card range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardSubspacesKerTransposeEqCardRangeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardSubspacesKerTransposeEqCardRangeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardSubspacesKerTransposeEqCardRange
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_b1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardSubspacesKerTransposeEqCardRangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_subspaces_ker_transpose_eq_card_range : ∀ (k : Type) [Field k] (m n j : ℕ) (z : Matrix (Fin m) (Fin n) k), Nat.card {W : Submodule k (Fin m → k) // Module.finrank k W + j = m ∧ W ≤ LinearMap.ker zᵀ.mulVecLin} = Nat.card {W' : Submodule k (Fin m → k) // Module.finrank k W' = j ∧ LinearMap.range z.mulVecLin ≤ W'} := by sorry

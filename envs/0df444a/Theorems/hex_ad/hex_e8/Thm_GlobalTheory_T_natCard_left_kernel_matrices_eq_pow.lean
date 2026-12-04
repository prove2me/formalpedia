-- Prove2me | Theorems.hex_ad.hex_e8.Thm_GlobalTheory_T_natCard_left_kernel_matrices_eq_pow
-- name    : GlobalTheory.T.natCard_left_kernel_matrices_eq_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:31:14.368421+00:00
-- url     : https://prove2.me/theorems/ade88400-4cf0-5a38-9e8e-a7a2630499f1
-- title:
--   T: nat Card left kernel matrices eq pow
-- statement:
--   The T construction uses the nat Card left kernel matrices eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NatCardMatricesMulEqZeroStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NatCardMatricesMulEqZeroStatement.lean#L8-L9

import Mathlib
import Definitions.hex_92.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCardMatricesMulEqZero
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCardMatricesMulEqZeroStatement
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

theorem GlobalTheory.T.natCard_left_kernel_matrices_eq_pow : ∀ (k : Type) [Field k] [Finite k] (m n j : ℕ) (A : Matrix (Fin n) (Fin n) k), Module.finrank k (LinearMap.range A.mulVecLin) + j = n → Nat.card {w : Matrix (Fin m) (Fin n) k // w * A = 0} = Nat.card k ^ (j * m) := by sorry

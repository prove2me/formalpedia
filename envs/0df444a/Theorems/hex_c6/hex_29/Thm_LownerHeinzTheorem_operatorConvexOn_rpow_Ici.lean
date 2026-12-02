-- Prove2me | Theorems.hex_c6.hex_29.Thm_LownerHeinzTheorem_operatorConvexOn_rpow_Ici
-- name    : LownerHeinzTheorem.operatorConvexOn_rpow_Ici
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:47:28.185722+00:00
-- url     : https://prove2.me/theorems/c62957c7-9cdb-5ac0-9512-27d85037d379
-- title:
--   Lowner Heinz Theorem: operator Convex On rpow Ici
-- statement:
--   Hilbert-space specialization of
--   `LownerHeinzCore.operatorConvexOn_rpow_Ici`
--   in `LownerHeinz/RpowOneTwo.lean`. See the Core theorem's docstring for sources.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinzTheorem.lean#L216-L221
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinzTheorem.lean#L216-L221

import Definitions.hex_c3.hex_91.Def_Quantum_TraceInequality_LownerHeinzCore
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Theorems.hex_10.hex_2f.Thm_LownerHeinzCore_Spectral_operatorConvexOn_rpow_Ici
import Theorems.hex_97.hex_6b.Thm_LownerHeinzCore_operatorConvexOn_rpow_Ici

set_option autoImplicit true
open LownerHeinzTheorem
universe u v
open CFC
variable {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [ContinuousFunctionalCalculus ℝ (ℋ →L[ℂ] ℋ) IsSelfAdjoint]
variable [Nontrivial (ℋ →L[ℂ] ℋ)]
attribute [local instance] LownerHeinzTheorem._p2m_local_instance_2d3004e482_31
attribute [local instance] LownerHeinzTheorem._p2m_local_instance_2d3004e482_35
omit [ContinuousFunctionalCalculus ℝ (ℋ →L[ℂ] ℋ) IsSelfAdjoint]

theorem LownerHeinzTheorem.operatorConvexOn_rpow_Ici : ∀ p ∈ Set.Icc (1 : ℝ) 2,
    OperatorConvexOn (ℋ := ℋ) (Set.Ici (0 : ℝ)) (fun x ↦ x ^ p) := by sorry

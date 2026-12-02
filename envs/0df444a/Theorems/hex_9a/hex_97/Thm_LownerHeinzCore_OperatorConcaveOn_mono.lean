-- Prove2me | Theorems.hex_9a.hex_97.Thm_LownerHeinzCore_OperatorConcaveOn_mono
-- name    : LownerHeinzCore.OperatorConcaveOn.mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:08.290005+00:00
-- url     : https://prove2.me/theorems/9a9724b4-e699-5370-badd-a693bef02e9e
-- title:
--   Operator Concave On: mono
-- statement:
--   Operator concavity on `t` restricts to any subset `s ⊆ t`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L385-L388
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L385-L388

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs
set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
omit [StarOrderedRing 𝓐] [Nontrivial 𝓐]

theorem LownerHeinzCore.OperatorConcaveOn.mono {s t : Set ℝ} {f : ℝ → ℝ}
    (h : OperatorConcaveOn (𝓐 := 𝓐) t f) (hst : s ⊆ t) :
    OperatorConcaveOn (𝓐 := 𝓐) s f := by sorry

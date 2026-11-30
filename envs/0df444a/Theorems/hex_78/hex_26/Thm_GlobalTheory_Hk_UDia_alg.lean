-- Prove2me | Theorems.hex_78.hex_26.Thm_GlobalTheory_Hk_UDia_alg
-- name    : GlobalTheory.Hk.UDia.alg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:08:53.311198+00:00
-- url     : https://prove2.me/theorems/78266159-d5f3-5915-9064-053442cc692f
-- title:
--   UDia: alg
-- statement:
--   The UDia construction uses the alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeUOperatorExplicitCommDiamondOperatorOfMatrix.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeUOperatorExplicitCommDiamondOperatorOfMatrix.lean#L18-L29

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_c1.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorExplicitCommDiamondOperatorOfMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.UDia

theorem GlobalTheory.Hk.UDia.alg (a b c d Y t w z j j' q : ℂ) (hq : q ≠ 0) (hdet : a*d - b*c = 1)
    (hY : b = a*j + j*j'*c - j'*d - q*Y) (hwq : w*q = t + j)
    (hzq : z*q*(c*t+d) = a*t + b + j'*(c*t+d)) :
    a*w + b = (c*t+d) * ((a*d - b*q*c - a*j*c) * z + (a*b + b*j'*c + a*Y)) ∧
    c*w + d = (c*t+d) * ((c*d - c^2*j - c*d*q) * z + (a*d + c*d*j' + c*Y)) := by sorry

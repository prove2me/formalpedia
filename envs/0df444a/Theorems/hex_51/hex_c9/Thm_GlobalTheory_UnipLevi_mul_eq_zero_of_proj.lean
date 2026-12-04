-- Prove2me | Theorems.hex_51.hex_c9.Thm_GlobalTheory_UnipLevi_mul_eq_zero_of_proj
-- name    : GlobalTheory.UnipLevi.mul_eq_zero_of_proj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:55:21.065208+00:00
-- url     : https://prove2.me/theorems/51c98e40-ba94-5ee1-83a5-89b4335bf00d
-- title:
--   Unip Levi: mul eq zero of proj
-- statement:
--   The Unip Levi construction uses the mul eq zero of proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentLeviMatrixActionIdentity.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentLeviMatrixActionIdentity.lean#L65-L67

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_91.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentLeviMatrixActionIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnipLevi
open Formalism.UG
variable {R : Type} [CommRing R]

theorem GlobalTheory.UnipLevi.mul_eq_zero_of_proj {n : ℕ} {a b r l : Matrix (Fin n) (Fin n) R} (ha : a = a * r) (hb : b = l * b)
    (hrl : r * l = 0) : a * b = 0 := by sorry

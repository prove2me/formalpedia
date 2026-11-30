-- Prove2me | Theorems.hex_b9.hex_f0.Thm_GlobalTheory_EtC_CupSpec_pv_eq
-- name    : GlobalTheory.EtC.CupSpec.pv_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:34:17.011005+00:00
-- url     : https://prove2.me/theorems/b9f02754-c9c7-57b1-a548-a70b293417f8
-- title:
--   Cup Spec: pv eq
-- statement:
--   The Cup Spec construction uses the pv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L127-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L127-L131

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]
variable {E : Spc} {U : Scheme.{0}}
variable {I J K : Cx R} (μ : Pair I J K) {n m : ℤ}

theorem GlobalTheory.EtC.CupSpec.pv_eq (a : Cochain ((chains R).obj E) I n) (b : Cochain ((chains R).obj E) J m) (w : ℤ) (p r : ℕ) (y : Sx E p U)
    (z : Sx E r U) (s t : ℤ) (hs : -(p : ℤ) + n = s) (ht : -(r : ℤ) + m = t) (h : s + t = w) :
    pv μ a b w p r y z = μ.mul U s t w h (ev a p s hs U y) (ev b r t ht U z) := by sorry

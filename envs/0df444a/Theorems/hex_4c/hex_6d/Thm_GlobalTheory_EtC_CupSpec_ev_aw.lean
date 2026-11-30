-- Prove2me | Theorems.hex_4c.hex_6d.Thm_GlobalTheory_EtC_CupSpec_ev_aw
-- name    : GlobalTheory.EtC.CupSpec.ev_aw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:34:17.08775+00:00
-- url     : https://prove2.me/theorems/4c6d364d-8ae5-54e7-b129-1af9de10acdb
-- title:
--   Cup Spec: ev aw
-- statement:
--   The Cup Spec construction uses the ev aw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L133-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L133-L139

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

theorem GlobalTheory.EtC.CupSpec.ev_aw {k : ℤ} {hk : n + m = k} {a : Cochain ((chains R).obj E) I n} {b : Cochain ((chains R).obj E) J m}
    {c : Cochain ((chains R).obj E) K k} (hc : μ.IsAW hk a b c) (N : ℕ) (w : ℤ) (h : -(N : ℤ) + k = w) (x : Sx E N U) :
    ev c N w h U x = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal N, sg (m * q.1) • pv μ a b w q.1 q.2 (cl x 0 q.1) (cl x q.1 q.2) := by sorry

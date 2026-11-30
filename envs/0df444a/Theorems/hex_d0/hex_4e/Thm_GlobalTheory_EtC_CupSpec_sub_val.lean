-- Prove2me | Theorems.hex_d0.hex_4e.Thm_GlobalTheory_EtC_CupSpec_sub_val
-- name    : GlobalTheory.EtC.CupSpec.sub_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:34:17.07739+00:00
-- url     : https://prove2.me/theorems/d04e46df-3e3f-544c-a0aa-2f1f3f8ee954
-- title:
--   Cup Spec: sub val
-- statement:
--   The Cup Spec construction uses the sub val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L45-L46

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

theorem GlobalTheory.EtC.CupSpec.sub_val {N j l : ℕ} (h : j + l ≤ N) (v : Fin (l + 1)) :
    (((SimplexCategory.subinterval j l h).toOrderHom v : Fin (N + 1)) : ℕ) = v + j := by sorry

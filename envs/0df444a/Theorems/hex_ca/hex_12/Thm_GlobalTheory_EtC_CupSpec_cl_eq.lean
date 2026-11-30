-- Prove2me | Theorems.hex_ca.hex_12.Thm_GlobalTheory_EtC_CupSpec_cl_eq
-- name    : GlobalTheory.EtC.CupSpec.cl_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:34:17.190686+00:00
-- url     : https://prove2.me/theorems/ca12e64c-3a03-50f5-baaf-bc35706df65b
-- title:
--   Cup Spec: cl eq
-- statement:
--   The Cup Spec construction uses the cl eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L111-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L111-L111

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

theorem GlobalTheory.EtC.CupSpec.cl_eq {N : ℕ} (x : Sx E N U) (j l : ℕ) (h : j + l ≤ N) : cl x j l = x.sub j l h := by sorry

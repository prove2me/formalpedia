-- Prove2me | Theorems.hex_5d.hex_25.Thm_GlobalTheory_EtC_CupSpec_telescope
-- name    : GlobalTheory.EtC.CupSpec.telescope
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:34:17.175153+00:00
-- url     : https://prove2.me/theorems/5d25d89c-60d6-5fa7-a437-409213dfdd6c
-- title:
--   Cup Spec: telescope
-- statement:
--   The Cup Spec construction uses the telescope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L69-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L69-L92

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

theorem GlobalTheory.EtC.CupSpec.telescope {N : ℕ} (x : Sx E (N + 1) U) {A : Type*} [AddCommGroup A] {p r : ℕ} (hN : p + r = N) (φ : Sx E p U → Sx E r U → A) :
    ∑ i : Fin (N + 2), (-1 : ℤ) ^ (i : ℕ) • φ ((x.face i).sub 0 p (by omega)) ((x.face i).sub p r (by omega)) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • φ ((x.sub 0 (p + 1) (by omega)).face i) (x.sub (p + 1) r (by omega)) +
      (-1 : ℤ) ^ p • ∑ j : Fin (r + 2), (-1 : ℤ) ^ (j : ℕ) •
        φ (x.sub 0 p (by omega)) ((x.sub p (r + 1) (by omega)).face j) := by sorry

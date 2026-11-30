-- Prove2me | Theorems.hex_5c.hex_16.Thm_LateralTheory_KummerTheory_AW_face_split
-- name    : LateralTheory.KummerTheory.AW.face_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:16:33.331752+00:00
-- url     : https://prove2.me/theorems/5c16eb79-99c0-5fb8-9433-5fb68dd5fc92
-- title:
--   AW: face split
-- statement:
--   The AW construction uses the face split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CupAWCutEv.lean#L160-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CupAWCutEv.lean#L160-L182

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AW
variable {R : Type} [CommRing R]
variable {E : Spc} {I : Cx R} {n : ℤ}
variable {U : Scheme.{0}} {G : Type*} [AddCommGroup G]

theorem LateralTheory.KummerTheory.AW.face_split {N : ℕ} (x : Sx E (N + 1) U) (p q : ℕ) (h : p + q = N) (f : Sx E p U → Sx E q U → G) :
    ∑ i : Fin (N + 2), (-1 : ℤ) ^ (i : ℕ) • f ((x.face i).sub 0 p (by omega)) ((x.face i).sub p q (by omega)) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • f ((x.sub 0 (p + 1) (by omega)).face i) (x.sub (p + 1) q (by omega)) +
      (-1 : ℤ) ^ p • ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) • f (x.sub 0 p (by omega)) ((x.sub p (q + 1) (by omega)).face j) := by sorry

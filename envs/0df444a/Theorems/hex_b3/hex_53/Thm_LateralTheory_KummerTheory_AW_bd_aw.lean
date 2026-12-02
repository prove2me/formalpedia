-- Prove2me | Theorems.hex_b3.hex_53.Thm_LateralTheory_KummerTheory_AW_bd_aw
-- name    : LateralTheory.KummerTheory.AW.bd_aw
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T13:50:16.407166+00:00
-- url     : https://prove2.me/theorems/b353ef0d-4ee3-534b-bb12-7a97370d3fd7
-- title:
--   AW: bd aw
-- statement:
--   The AW construction uses the bd aw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CupAWCutEv.lean#L188-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CupAWCutEv.lean#L188-L209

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

theorem LateralTheory.KummerTheory.AW.bd_aw (F : ∀ p q : ℕ, Sx E p U → Sx E q U → G) (c c' : ℕ → ℤ) (hc : ∀ p, c' (p + 1) = c p) (M : ℕ) (x : Sx E M U) :
    bd (fun N y => ∑ p : Fin (N + 1), c p • F p (N - p) (y.sub 0 p (by omega)) (y.sub p (N - p) (by omega))) M x =
      ∑ p : Fin (M + 1), (c' p • bd (fun a y => F a (M - p) y (x.sub p (M - p) (by omega))) p (x.sub 0 p (by omega)) +
        c p • (-1 : ℤ) ^ (p : ℕ) • bd (fun b z => F p b (x.sub 0 p (by omega)) z) (M - p) (x.sub p (M - p) (by omega))) := by sorry

-- Prove2me | Theorems.hex_ba.hex_7e.Thm_GlobalTheory_EtC_Gysin_pairing_zero
-- name    : GlobalTheory.EtC.Gysin.pairing_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:24:55.270153+00:00
-- url     : https://prove2.me/theorems/ba7e2375-e6ea-5ec6-a8ad-073aa0454110
-- title:
--   Gysin: pairing zero
-- statement:
--   The Gysin construction uses the pairing zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PushWithIsTranspose.lean#L126-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PushWithIsTranspose.lean#L126-L128

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_44.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReductionUniformizerPoint
import Definitions.hex_fd.hex_51.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PushWithIsTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Gysin
open GlobalTheory.EtC
variable {q : ℕ}
variable {Z X : Scheme.{0}} (f : Z ⟶ X) (dZ dX : ℕ) (tZ : Ht q (sch.obj Z) (2 * dZ) dZ →+ ZMod q)
  (tX : Ht q (sch.obj X) (2 * dX) dX →+ ZMod q) (b i : ℤ)
variable {f dZ dX tZ tX b i}

theorem GlobalTheory.EtC.Gysin.pairing_zero {d : ℕ} (t : Ht q (sch.obj X) (2 * d) d →+ ZMod q) {n j : ℤ}
    (y : Ht q (sch.obj X) (2 * d - n) (d - j)) : pairing q d t (0 : Ht q (sch.obj X) n j) y = 0 := by sorry

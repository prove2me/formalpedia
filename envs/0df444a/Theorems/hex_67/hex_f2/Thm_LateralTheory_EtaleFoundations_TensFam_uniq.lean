-- Prove2me | Theorems.hex_67.hex_f2.Thm_LateralTheory_EtaleFoundations_TensFam_uniq
-- name    : LateralTheory.EtaleFoundations.TensFam.uniq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:35:40.351291+00:00
-- url     : https://prove2.me/theorems/67f2975d-066c-53f7-b101-450130fea06d
-- title:
--   Tens Fam: uniq
-- statement:
--   The Tens Fam construction uses the uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorHomDescendsAlongTensorPairing.lean#L80-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorHomDescendsAlongTensorPairing.lean#L80-L87

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ad.hex_c9.Def_Development_EtaleCohomology_TateTwists_EtaleTensorComplexDescendsNaturalFamily
import Definitions.hex_ba.hex_13.Def_Development_EtaleCohomology_TateTwists_EtaleTensorHomDescendsAlongTensorPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TensFam
variable {R S : Type} [CommRing R] [CommRing S] {I J K : Cx R}
variable (τ : Pair I J K) (hτ : τ.IsTensor) (w : ℤ) (M : Shv S) (b : ∀ U : Scheme.{0}, Tens I J U w →+ Sec M U)
  (hb : ∀ (V U : Scheme.{0}) (g : V ⟶ U) x, Sec.res g (b U x) = b V (Tens.res g w x))
include hτ hb

theorem LateralTheory.EtaleFoundations.TensFam.uniq {U : Scheme.{0}} {y : Sec (K.X w) U} {s s' : Sec M U}
    (h1 : Good τ w M b U y s) (h2 : Good τ w M b U y s') : s = s' := by sorry

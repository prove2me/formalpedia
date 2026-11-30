-- Prove2me | Theorems.hex_ac.hex_5f.Thm_LateralTheory_EtaleFoundations_EtaDelta_mul_zsmul_left
-- name    : LateralTheory.EtaleFoundations.EtaDelta.mul_zsmul_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:53:14.146259+00:00
-- url     : https://prove2.me/theorems/ac5f37d3-3939-5bf9-8393-4d2dc7e07482
-- title:
--   Eta Delta: mul zsmul left
-- statement:
--   The Eta Delta construction uses the mul zsmul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CupflipEtaDeltaPf.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CupflipEtaDeltaPf.lean#L71-L73

import Definitions.hex_4d.hex_af.Def_Development_EtaleCohomology_TateTwists_CupflipHomotopyPf
import Definitions.hex_4d.hex_57.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibnizOfPairing
import Definitions.hex_b9.hex_f2.Def_Development_EtaleCohomology_TateTwists_CupflipEtaDeltaPf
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
open LateralTheory.KummerTheory.AW LateralTheory.EtaleFoundations.AWLeib
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.EtaDelta
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.EtaDelta.mul_zsmul_left {I J K : Cx R} (μ : Pair I J K) (U : Scheme.{0}) (s t w : ℤ) (h : s + t = w) (c : ℤ)
    (a : Sec (I.X s) U) (b : Sec (J.X t) U) : μ.mul U s t w h (c • a) b = c • μ.mul U s t w h a b := by sorry

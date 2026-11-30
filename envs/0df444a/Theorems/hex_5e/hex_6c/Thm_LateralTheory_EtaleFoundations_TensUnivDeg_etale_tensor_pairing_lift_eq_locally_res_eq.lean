-- Prove2me | Theorems.hex_5e.hex_6c.Thm_LateralTheory_EtaleFoundations_TensUnivDeg_etale_tensor_pairing_lift_eq_locally_res_eq
-- name    : LateralTheory.EtaleFoundations.TensUnivDeg.etale_tensor_pairing_lift_eq_locally_res_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:51:31.807134+00:00
-- url     : https://prove2.me/theorems/5e6c9b8f-d911-5916-b3ed-85b238257ee8
-- title:
--   Tens Univ Deg: etale tensor pairing lift eq locally res eq
-- statement:
--   The Tens Univ Deg construction uses the etale tensor pairing lift eq locally res eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorPairingDegreewiseUniversalOfSheafific.lean#L98-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorPairingDegreewiseUniversalOfSheafific.lean#L98-L102

import Definitions.hex_17.hex_a9.Def_Development_EtaleCohomology_TateTwists_EtaleTensorUniversalPropertyOfDegreewise
import Definitions.hex_4a.hex_fd.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairingDegreewiseUniversalOfSheafific
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TensUnivDeg
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.TensUnivDeg.etale_tensor_pairing_lift_eq_locally_res_eq {I J K : Cx R} (τ : Pair I J K) (hτ : τ.IsTensor) (w : ℤ) {U : Scheme.{0}}
    (x y : Tens I J U w) (h : τ.lift U w x = τ.lift U w y) :
    Loc U fun _ g => Tens.res g w x = Tens.res g w y := by sorry

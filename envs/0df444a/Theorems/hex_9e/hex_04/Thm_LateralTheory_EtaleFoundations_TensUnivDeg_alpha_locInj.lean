-- Prove2me | Theorems.hex_9e.hex_04.Thm_LateralTheory_EtaleFoundations_TensUnivDeg_alpha_locInj
-- name    : LateralTheory.EtaleFoundations.TensUnivDeg.alpha_locInj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:51:24.285008+00:00
-- url     : https://prove2.me/theorems/9e048448-2ede-532f-9418-e6338beb49e8
-- title:
--   Tens Univ Deg: alpha loc Inj
-- statement:
--   The Tens Univ Deg construction uses the alpha loc Inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorPairingDegreewiseUniversalOfSheafific.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorPairingDegreewiseUniversalOfSheafific.lean#L104-L108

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

theorem LateralTheory.EtaleFoundations.TensUnivDeg.alpha_locInj {I J K : Cx R} (τ : Pair I J K) (hτ : τ.IsTensor) (w : ℤ) :
    Presheaf.IsLocallyInjective Scheme.etaleTopology (alpha τ w) := by sorry

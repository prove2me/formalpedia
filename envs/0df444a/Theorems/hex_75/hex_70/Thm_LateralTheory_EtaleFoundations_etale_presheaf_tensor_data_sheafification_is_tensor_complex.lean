-- Prove2me | Theorems.hex_75.hex_70.Thm_LateralTheory_EtaleFoundations_etale_presheaf_tensor_data_sheafification_is_tensor_complex
-- name    : LateralTheory.EtaleFoundations.etale_presheaf_tensor_data_sheafification_is_tensor_complex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:30:08.212685+00:00
-- url     : https://prove2.me/theorems/7570b9c7-5761-50b2-9467-5d33525e1d2e
-- title:
--   Etale Foundations: etale presheaf tensor data sheafification is tensor complex
-- statement:
--   The Etale Foundations construction uses the etale presheaf tensor data sheafification is tensor complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TtTensExPfSh.lean#L73-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TtTensExPfSh.lean#L73-L73

import Definitions.hex_67.hex_fe.Def_Development_EtaleCohomology_TateTwists_TtTensExPfLoc
import Definitions.hex_c7.hex_73.Def_Development_EtaleCohomology_TateTwists_TtTensExPfSh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.EtaleFoundations
variable {R : Type} [CommRing R]
noncomputable section

theorem LateralTheory.EtaleFoundations.etale_presheaf_tensor_data_sheafification_is_tensor_complex : tt_tens_sheafify := by sorry

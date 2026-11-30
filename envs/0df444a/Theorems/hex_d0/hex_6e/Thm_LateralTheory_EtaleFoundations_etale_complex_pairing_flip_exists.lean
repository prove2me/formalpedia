-- Prove2me | Theorems.hex_d0.hex_6e.Thm_LateralTheory_EtaleFoundations_etale_complex_pairing_flip_exists
-- name    : LateralTheory.EtaleFoundations.etale_complex_pairing_flip_exists
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:21:56.507163+00:00
-- url     : https://prove2.me/theorems/d06ece59-4310-5472-91e2-d23acc9030bc
-- title:
--   Etale Foundations: etale complex pairing flip exists
-- statement:
--   The Etale Foundations construction uses the etale complex pairing flip exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/IsTensorFlip.lean#L123-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/IsTensorFlip.lean#L123-L131

import Definitions.hex_db.hex_67.Def_Development_EtaleCohomology_TateTwists_EtaleComplexPairingFlipExists
import Definitions.hex_4e.hex_33.Def_Development_EtaleCohomology_TateTwists_IsTensorFlip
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
open scoped DirectSum TensorProduct

theorem LateralTheory.EtaleFoundations.etale_complex_pairing_flip_exists : LateralTheory.EtaleFoundations.EtaleComplexPairingFlipExists := by sorry

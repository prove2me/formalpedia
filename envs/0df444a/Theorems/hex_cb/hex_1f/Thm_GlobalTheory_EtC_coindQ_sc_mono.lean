-- Prove2me | Theorems.hex_cb.hex_1f.Thm_GlobalTheory_EtC_coindQ_sc_mono
-- name    : GlobalTheory.EtC.coindQ_sc_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:29:32.151166+00:00
-- url     : https://prove2.me/theorems/cb1fc07f-b3b8-54b9-9c2f-cac2e9dbda08
-- title:
--   Et C: coind Q sc mono
-- statement:
--   The Et C construction uses the coind Q sc mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCoinductionComplexAugmentationQuasiIso.lean#L125-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCoinductionComplexAugmentationQuasiIso.lean#L125-L131

import Mathlib
import Definitions.hex_d8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoinductionAugmentationCompDEqZero
import Definitions.hex_4b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafShortComplexExactIffLocallyStatement
import Definitions.hex_78.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeHomSectionsStatement
import Definitions.hex_76.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoinductionComplexAugmentationQuasiIso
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
open GlobalTheory GlobalTheory.EtC
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.coindQ_sc_mono {S : Type} [CommRing S] (φ : R →+* S) (J : Shv R) : Mono (coindQ_sc φ J).f := by sorry

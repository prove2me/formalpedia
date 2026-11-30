-- Prove2me | Theorems.hex_b9.hex_73.Thm_LateralTheory_E_FirstChernNaturality_etale_first_chern_class_natural_of_spec
-- name    : LateralTheory.E.FirstChernNaturality.etale_first_chern_class_natural_of_spec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:36:00.288511+00:00
-- url     : https://prove2.me/theorems/b97306fe-c25a-5a63-8f77-51984bb3420d
-- title:
--   First Chern Naturality: etale first chern class natural of spec
-- statement:
--   The First Chern Naturality construction uses the etale first chern class natural of spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FirstChernNaturality.lean#L52-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FirstChernNaturality.lean#L52-L68

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_7e.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_FirstChernNaturality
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
open LateralTheory LateralTheory.E LateralTheory.E.FirstChernNaturality
variable {R : Type} [CommRing R]

theorem LateralTheory.E.FirstChernNaturality.etale_first_chern_class_natural_of_spec (hC1 : LateralTheory.E.CupProductRingLaws.EtaleFirstChernClassRepresentedByChernCocycle) : LateralTheory.E.CupProductRingLaws.EtaleFirstChernClassNaturalUnderPullback := by sorry

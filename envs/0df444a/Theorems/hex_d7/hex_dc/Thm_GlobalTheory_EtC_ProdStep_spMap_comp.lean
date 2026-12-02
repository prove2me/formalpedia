-- Prove2me | Theorems.hex_d7.hex_dc.Thm_GlobalTheory_EtC_ProdStep_spMap_comp
-- name    : GlobalTheory.EtC.ProdStep.spMap_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:36:46.02016+00:00
-- url     : https://prove2.me/theorems/d7dc58b7-f53e-5238-9a30-416a2d54f8be
-- title:
--   Prod Step: sp Map comp
-- statement:
--   The Prod Step construction uses the sp Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormsIntegrallyEquivalentAlmostAll.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormsIntegrallyEquivalentAlmostAll.lean#L18-L20

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_c5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyProdRingProjectionsBijective
import Definitions.hex_52.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormsIntegrallyEquivalentAlmostAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ProdStep

theorem GlobalTheory.EtC.ProdStep.spMap_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spMap (g.comp f) = spMap g ≫ spMap f := by sorry

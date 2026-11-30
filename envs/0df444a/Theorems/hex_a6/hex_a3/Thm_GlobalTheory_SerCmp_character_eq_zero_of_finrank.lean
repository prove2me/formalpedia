-- Prove2me | Theorems.hex_a6.hex_a3.Thm_GlobalTheory_SerCmp_character_eq_zero_of_finrank
-- name    : GlobalTheory.SerCmp.character_eq_zero_of_finrank
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:51:10.455247+00:00
-- url     : https://prove2.me/theorems/a6a3ef38-4921-5793-8069-824eb8cd8613
-- title:
--   Ser Cmp: character eq zero of finrank
-- statement:
--   The Ser Cmp construction uses the character eq zero of finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumCentralIdempotentOfIrrCharacterEqSimple.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumCentralIdempotentOfIrrCharacterEqSimple.lean#L23-L28

import Mathlib
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_0f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonListLength
import Definitions.hex_aa.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumCentralIdempotentOfIrrCharacterEqSimple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Polynomial
open GlobalTheory GlobalTheory.SerCmp

theorem GlobalTheory.SerCmp.character_eq_zero_of_finrank {G : Type} [Group G] (τ : FDRep ℂ G)
    (h : Module.finrank ℂ τ.V = 0) (x : G) : τ.character x = 0 := by sorry

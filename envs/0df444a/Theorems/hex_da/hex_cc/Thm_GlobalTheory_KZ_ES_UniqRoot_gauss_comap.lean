-- Prove2me | Theorems.hex_da.hex_cc.Thm_GlobalTheory_KZ_ES_UniqRoot_gauss_comap
-- name    : GlobalTheory.KZ.ES.UniqRoot.gauss_comap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:44:37.0777+00:00
-- url     : https://prove2.me/theorems/dacc52e6-88db-50ec-9236-946b9d8c3a7f
-- title:
--   Uniq Root: gauss comap
-- statement:
--   The Uniq Root construction uses the gauss comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaussValuationUniqueOnLthRootLevelFields.lean#L58-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaussValuationUniqueOnLthRootLevelFields.lean#L58-L69

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_8e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerUnitsFiniteModPowersAtLevel
import Definitions.hex_52.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussExtensionUniqueOfGaussStatement
import Definitions.hex_5b.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetSpanPrincipalCongruenceLevelFunctionStatement
import Definitions.hex_53.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussValuationUniqueOnLthRootLevelFields
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.UniqRoot

theorem GlobalTheory.KZ.ES.UniqRoot.gauss_comap {F E : Type} [Field F] [Field E] [Algebra F E] {t : E} (L : IntermediateField F E) (ht : t ∈ L)
    {V : ValuationSubring F} {W : ValuationSubring E} (h : Gauss t V W) :
    Gauss (⟨t, ht⟩ : L) V (W.comap (algebraMap L E)) := by sorry

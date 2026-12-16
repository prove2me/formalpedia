-- Prove2me | Theorems.hex_c5.hex_7c.Thm_GlobalTheory_QPic_pic0
-- name    : GlobalTheory.QPic.pic0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:59:24.811322+00:00
-- url     : https://prove2.me/theorems/c57c23de-d400-545d-b7ed-6d7875bbf86b
-- title:
--   QPic: pic0
-- statement:
--   The QPic construction uses the pic0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicGenericFibreQuotientStrictHenselisationNoTors.lean#L11-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicGenericFibreQuotientStrictHenselisationNoTors.lean#L11-L11

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_3c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicLocalizationStrictHenselisationNoTorsion
import Definitions.hex_71.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocIndEtaleIsDomainIsIntegrallyClosed
import Definitions.hex_13.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicEqOneOfForallPrimeMaximalStatement
import Definitions.hex_41.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndEtalePrimeComparison
import Definitions.hex_8c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicGenericFibreQuotientStrictHenselisationNoTors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
open GlobalTheory GlobalTheory.QPic

theorem GlobalTheory.QPic.pic0 : ∀ (R : Type) [CommRing R], (∀ P : Ideal R, P.IsPrime → P.IsMaximal) → ∀ c : CommRing.Pic R, c = 1 := by sorry

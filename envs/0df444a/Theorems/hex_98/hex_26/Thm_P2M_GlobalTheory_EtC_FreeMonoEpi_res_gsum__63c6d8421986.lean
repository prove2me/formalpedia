-- Prove2me | Theorems.hex_98.hex_26.Thm_P2M_GlobalTheory_EtC_FreeMonoEpi_res_gsum__63c6d8421986
-- name    : P2M_GlobalTheory_EtC_FreeMonoEpi_res_gsum__63c6d8421986
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T23:02:16.6438+00:00
-- url     : https://prove2.me/theorems/98260577-63ba-59ef-8518-87dece165b39
-- title:
--   P2 M Global Theory Et C Free Mono Epi res gsum  63c6d8421986: P2 M Global Theory Et C Free Mono Epi res gsum  63c6d8421986
-- statement:
--   The P2 M Global Theory Et C Free Mono Epi res gsum  63c6d8421986 construction uses the P2 M Global Theory Et C Free Mono Epi res gsum  63c6d8421986 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeEtaleModuleSheafMapMonoEpiIso.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeEtaleModuleSheafMapMonoEpiIso.lean#L45-L48

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_78.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeHomSectionsStatement
import Definitions.hex_26.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleSheafSectionLocallyFiniteCombinationStatement
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_83.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigEtaleModuleSheafMonoEpiIffSectionsStatement
import Definitions.hex_7c.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleModuleSheafMapMonoEpiIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.FreeMonoEpi

theorem P2M_GlobalTheory_EtC_FreeMonoEpi_res_gsum__63c6d8421986 (R : Type) [CommRing R] (P : PSh) {W V : Scheme.{0}} (k : W ⟶ V) (c : P.obj (op V) →₀ ULift.{1} R) :
    Sec.res k (gsum R P V c) = gsum R P W (Finsupp.mapDomain (P.map k.op) c) := by sorry

alias «GlobalTheory».«EtC».«FreeMonoEpi».«res_gsum'» := P2M_GlobalTheory_EtC_FreeMonoEpi_res_gsum__63c6d8421986

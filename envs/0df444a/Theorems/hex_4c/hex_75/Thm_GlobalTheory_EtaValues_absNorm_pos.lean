-- Prove2me | Theorems.hex_4c.hex_75.Thm_GlobalTheory_EtaValues_absNorm_pos
-- name    : GlobalTheory.EtaValues.absNorm_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:37:01.969238+00:00
-- url     : https://prove2.me/theorems/4c75b3f8-ef50-5dd3-9e04-b41985bddf26
-- title:
--   Eta Values: abs Norm pos
-- statement:
--   The Eta Values construction uses the abs Norm pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HvMemOfInert.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HvMemOfInert.lean#L21-L22

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_2e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasProdQuadExtLocalEulerFactorInvInv
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharValuesInNumberField
import Definitions.hex_35.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HvMemOfInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory GlobalTheory.EtaValues
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.EtaValues.absNorm_pos (v : HeightOneSpectrum (𝓞 L)) : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by sorry

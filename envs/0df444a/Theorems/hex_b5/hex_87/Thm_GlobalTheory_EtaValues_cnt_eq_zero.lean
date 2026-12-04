-- Prove2me | Theorems.hex_b5.hex_87.Thm_GlobalTheory_EtaValues_cnt_eq_zero
-- name    : GlobalTheory.EtaValues.cnt_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:37:03.453489+00:00
-- url     : https://prove2.me/theorems/b587ef05-35b7-57e4-9bb4-18fa7bb53e02
-- title:
--   Eta Values: cnt eq zero
-- statement:
--   The Eta Values construction uses the cnt eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HvMemOfInert.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HvMemOfInert.lean#L48-L51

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

theorem GlobalTheory.EtaValues.cnt_eq_zero {a : 𝓞 L} (ha : a ≠ 0) {v : HeightOneSpectrum (𝓞 L)} (h : a ∉ v.asIdeal) : cnt a v = 0 := by sorry

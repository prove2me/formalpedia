-- Prove2me | Theorems.hex_a3.hex_37.Thm_GlobalTheory_AlmostEt_exists_eq_of_smul_mk_eq_zero
-- name    : GlobalTheory.AlmostEt.exists_eq_of_smul_mk_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:06:23.503079+00:00
-- url     : https://prove2.me/theorems/a33772e8-3367-55c0-a381-2b6b514ef950
-- title:
--   Almost Et: exists eq of smul mk eq zero
-- statement:
--   The Almost Et construction uses the exists eq of smul mk eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsEqOfSmulMkEqZero.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsEqOfSmulMkEqZero.lean#L15-L21

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_c2.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationOnExtensionCubeDefectStatement
import Definitions.hex_33.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KaehlerRelationOfDerivationOnLargeSubalgebraStatement
import Definitions.hex_d2.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTowerUnionZetaDerivationModIntegralClosureStatement
import Definitions.hex_9f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTowerUnionQDerivationModIntegralClosureStatement
import Definitions.hex_af.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlmostDualTraceDataTowerUnionAdjoinStatement
import Definitions.hex_a1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqOfSmulMkEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt

theorem GlobalTheory.AlmostEt.exists_eq_of_smul_mk_eq_zero {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
    (s : integralClosure (O0 p) Ω) (ω : Ω)
    (h : s • (Submodule.Quotient.mk ω : Frac p Ω) = 0) :
    ∃ t : integralClosure (O0 p) Ω, (t : Ω) = (s : Ω) * ω := by sorry

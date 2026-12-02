-- Prove2me | Theorems.hex_bd.hex_b5.Thm_GlobalTheory_EtC_GalSec_Tens_lem_dep
-- name    : GlobalTheory.EtC.GalSec.Tens.lem_dep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:37:52.957383+00:00
-- url     : https://prove2.me/theorems/bdb5e396-2ff0-5656-807f-7edc064aec5a
-- title:
--   Tens: lem dep
-- statement:
--   The Tens construction uses the lem dep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisLocallyConstantTupleRingTensorPowerUnivers.lean#L44-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisLocallyConstantTupleRingTensorPowerUnivers.lean#L44-L77

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_67.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantApply
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdSubConjEqZero
import Definitions.hex_ee.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisLocallyConstantTupleRingTensorPowerUnivers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory.EtC.GalSec

theorem GlobalTheory.EtC.GalSec.Tens.lem_dep : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (k : ℕ) (φ : GlobalTheory.EtC.GalSec.LCRing K Ω k), ∃ θ : Ω, GlobalTheory.EtC.GalSec.Tens.DependsOn K Ω k θ φ := by sorry

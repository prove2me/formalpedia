-- Prove2me | Theorems.hex_86.hex_21.Thm_GlobalTheory_ResidueNorm_isIntB_add
-- name    : GlobalTheory.ResidueNorm.isIntB_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:20.966129+00:00
-- url     : https://prove2.me/theorems/8621cd04-eabf-5cc5-b1cb-4afb68323dc6
-- title:
--   Residue Norm: is Int B add
-- statement:
--   The Residue Norm construction uses the is Int B add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTwistedNormModMaxIdealAdicTensor.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTwistedNormModMaxIdealAdicTensor.lean#L17-L19

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_72.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmallB
import Definitions.hex_79.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingNormFormSurjective
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_e9.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwistedNormModMaxIdealAdicTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.ResidueNorm
variable (v : HeightOneSpectrum ℤ) {M : Type} [AddCommGroup M] [Module ℚ M] {κ : Type}
  (b : Module.Basis κ ℚ M)

theorem GlobalTheory.ResidueNorm.isIntB_add {x y : v.adicCompletion ℚ ⊗[ℚ] M} (hx : IsIntB v b x) (hy : IsIntB v b y) :
    IsIntB v b (x + y) := by sorry

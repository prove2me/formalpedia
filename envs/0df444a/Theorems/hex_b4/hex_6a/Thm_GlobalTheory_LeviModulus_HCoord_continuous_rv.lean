-- Prove2me | Theorems.hex_b4.hex_6a.Thm_GlobalTheory_LeviModulus_HCoord_continuous_rv
-- name    : GlobalTheory.LeviModulus.HCoord.continuous_rv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:11:23.308963+00:00
-- url     : https://prove2.me/theorems/b46aa655-c053-5271-a570-21f8ea8268f7
-- title:
--   HCoord: continuous rv
-- statement:
--   The HCoord construction uses the continuous rv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalHomeomorphHeisenberg.lean#L128-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalHomeomorphHeisenberg.lean#L128-L131

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCA
import Definitions.hex_13.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatMulVec
import Definitions.hex_73.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMMulVecIncV
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalHomeomorphHeisenberg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LeviModulus GlobalTheory.UnipMass GlobalTheory.LeviModulus.HCoord
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviModulus GlobalTheory.LeviModulus.HCoord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n n₁ : ℕ} {X : Spc F E n} {H : Plane E n n₁}

theorem GlobalTheory.LeviModulus.HCoord.continuous_rv : Continuous (rv σ X H) := by sorry

-- Prove2me | Theorems.hex_56.hex_7e.Thm_GlobalTheory_EisReduce_cpow_bound
-- name    : GlobalTheory.EisReduce.cpow_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T04:21:47.721226+00:00
-- url     : https://prove2.me/theorems/567e3aa6-70f4-58a6-9f3b-0e5ee8af3fab
-- title:
--   Eis Reduce: cpow bound
-- statement:
--   The Eis Reduce construction uses the cpow bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisAtMinusRhoOfCore.lean#L81-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisAtMinusRhoOfCore.lean#L81-L97

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_8d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSqFundamentalDomain
import Definitions.hex_24.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSig
import Definitions.hex_f2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerFiniteIndexChainStatement
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaHeightAdaptedLatticeStatement
import Definitions.hex_aa.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRhoOfCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisReduce
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.SquareIntegrability
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.EisReduce.cpow_bound {x : ℝ} (hx : 0 < x) (z₀ ρ : ℂ) {s : ℂ} (hs : s ∈ Metric.ball z₀ 1) :
    ‖(x : ℂ) ^ (-(s + ρ))‖ ≤ x ^ (‖z₀‖ + 1 + ‖ρ‖) + x ^ (-(‖z₀‖ + 1 + ‖ρ‖)) := by sorry

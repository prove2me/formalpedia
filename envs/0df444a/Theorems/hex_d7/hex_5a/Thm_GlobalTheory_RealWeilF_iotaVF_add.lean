-- Prove2me | Theorems.hex_d7.hex_5a.Thm_GlobalTheory_RealWeilF_iotaVF_add
-- name    : GlobalTheory.RealWeilF.iotaVF_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T14:59:12.806449+00:00
-- url     : https://prove2.me/theorems/d75a9b2d-eb93-5d02-b9bc-b82ca841ba56
-- title:
--   Real Weil F: iota VF add
-- statement:
--   The Real Weil F construction uses the iota VF add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTopologicalRingAE.lean#L163-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTopologicalRingAE.lean#L163-L168

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix BoundedContinuousFunction
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix
open GlobalTheory GlobalTheory.RealWeilF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.RealWeilF.iotaVF_add {nS nT : ℕ} (ι : (InfinitePlace F → ℂ) →+ AEF F E) (v v' : IxF F nS nT → ℂ) :
    iotaVF ι (v + v') = iotaVF ι v + iotaVF ι v' := by sorry

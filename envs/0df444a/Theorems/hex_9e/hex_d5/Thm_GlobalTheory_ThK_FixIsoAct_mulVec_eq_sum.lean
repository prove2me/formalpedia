-- Prove2me | Theorems.hex_9e.hex_d5.Thm_GlobalTheory_ThK_FixIsoAct_mulVec_eq_sum
-- name    : GlobalTheory.ThK.FixIsoAct.mulVec_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:19:01.25805+00:00
-- url     : https://prove2.me/theorems/9ed53325-d86c-526c-a4e2-0e0486825128
-- title:
--   Fix Iso Act: mul Vec eq sum
-- statement:
--   The Fix Iso Act construction uses the mul Vec eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneEisensteinConstantTerm.lean#L96-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneEisensteinConstantTerm.lean#L96-L99

import Mathlib
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_27.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneEisensteinConstantTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open Matrix
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FixIsoAct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.FixIsoAct.mulVec_eq_sum {n m : ℕ} (ι : Matrix (Fin n) (Fin m) E) (z : Fin m → AE F E) :
    incM F ι *ᵥ z = ∑ k, z k • incV F (ι *ᵥ Pi.single k 1) := by sorry

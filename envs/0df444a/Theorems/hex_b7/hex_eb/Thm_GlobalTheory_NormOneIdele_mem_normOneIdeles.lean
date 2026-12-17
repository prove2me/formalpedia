-- Prove2me | Theorems.hex_b7.hex_eb.Thm_GlobalTheory_NormOneIdele_mem_normOneIdeles
-- name    : GlobalTheory.NormOneIdele.mem_normOneIdeles
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:28:47.788404+00:00
-- url     : https://prove2.me/theorems/b7eb689b-1a44-5a58-a530-7896e11e3d37
-- title:
--   Norm One Idele: mem norm One Ideles
-- statement:
--   The Norm One Idele construction uses the mem norm One Ideles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemNormOneIdeles.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemNormOneIdeles.lean#L36-L36

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ac.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftDef
import Definitions.hex_f5.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationSplitPlaceSkewHermitianUnitar
import Definitions.hex_c8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPlaceSplitsCompletelyNotMemEmbedding
import Definitions.hex_63.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNormOneIdeles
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LiftConst
noncomputable section
open GlobalTheory GlobalTheory.NormOneIdele
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.NormOneIdele.mem_normOneIdeles {σ : E →ₐ[F] E} {z : (AE F E)ˣ} : z ∈ N1 F E σ ↔ (z : AE F E) * cA σ (z : AE F E) = 1 := by sorry

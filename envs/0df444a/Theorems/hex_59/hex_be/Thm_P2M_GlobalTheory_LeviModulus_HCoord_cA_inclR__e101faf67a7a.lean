-- Prove2me | Theorems.hex_59.hex_be.Thm_P2M_GlobalTheory_LeviModulus_HCoord_cA_inclR__e101faf67a7a
-- name    : P2M_GlobalTheory_LeviModulus_HCoord_cA_inclR__e101faf67a7a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:34:21.733077+00:00
-- url     : https://prove2.me/theorems/59be7d68-02f7-5434-a08e-fb3eea07124f
-- title:
--   P2 M Global Theory Levi Modulus HCoord c A incl R  e101faf67a7a: P2 M Global Theory Levi Modulus HCoord c A incl R  e101faf67a7a
-- statement:
--   The P2 M Global Theory Levi Modulus HCoord c A incl R  e101faf67a7a construction uses the P2 M Global Theory Levi Modulus HCoord c A incl R  e101faf67a7a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IncMMulVecIncV.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IncMMulVecIncV.lean#L17-L18

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCA
import Definitions.hex_13.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatMulVec
import Definitions.hex_73.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMMulVecIncV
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LeviModulus GlobalTheory.UnipMass
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviModulus GlobalTheory.LeviModulus.HCoord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_LeviModulus_HCoord_cA_inclR__e101faf67a7a (σ : E →ₐ[F] E) (a : E) : cA σ (inclR (F := F) (AF F) a) = inclR (F := F) (AF F) (σ a) := by sorry

alias «GlobalTheory».«LeviModulus».«HCoord».«cA_inclR'» := P2M_GlobalTheory_LeviModulus_HCoord_cA_inclR__e101faf67a7a

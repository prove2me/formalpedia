-- Prove2me | Theorems.hex_ae.hex_76.Thm_GlobalTheory_TamOne_IntLocComplete_tmul_eq_smul
-- name    : GlobalTheory.TamOne.IntLocComplete.tmul_eq_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:00:43.401444+00:00
-- url     : https://prove2.me/theorems/ae76cfb0-7819-5a79-a825-55c9831417af
-- title:
--   Int Loc Complete: tmul eq smul
-- statement:
--   The Int Loc Complete construction uses the tmul eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAdicCompleteLocalExtensionIdeal.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAdicCompleteLocalExtensionIdeal.lean#L29-L35

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_b6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_GaussRingCompletionRename
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_91.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteLocalExtensionIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
noncomputable section
open GlobalTheory GlobalTheory.TamOne GlobalTheory.TamOne.IntLocComplete
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
attribute [local instance] ovAlg

theorem GlobalTheory.TamOne.IntLocComplete.tmul_eq_smul {a : Fv F v} (ha : a ∈ v.adicCompletionIntegers F) (x : 𝓞 E) :
    (⟨a ⊗ₜ[F] (x : E), tmul_mem_intLoc ha x⟩ : intLoc F E v) =
      (⟨a, ha⟩ : v.adicCompletionIntegers F) • intLocIncl v x := by sorry

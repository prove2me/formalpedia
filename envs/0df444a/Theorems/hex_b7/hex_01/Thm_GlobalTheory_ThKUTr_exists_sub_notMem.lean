-- Prove2me | Theorems.hex_b7.hex_01.Thm_GlobalTheory_ThKUTr_exists_sub_notMem
-- name    : GlobalTheory.ThKUTr.exists_sub_notMem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:14:28.740359+00:00
-- url     : https://prove2.me/theorems/b7018d26-8e96-52f7-ab54-893d2f9a37d4
-- title:
--   Th KUTr: exists sub not Mem
-- statement:
--   The Th KUTr construction uses the exists sub not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedCmData.lean#L48-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedCmData.lean#L48-L62

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_ae.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCmData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
open GlobalTheory GlobalTheory.ThKUTr

theorem GlobalTheory.ThKUTr.exists_sub_notMem {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (σ : E →ₐ[F] E) (hne : ¬ ∀ x, σ x = x) (hU : Algebra.Unramified (𝓞 F) (𝓞 E))
    (P : Ideal (𝓞 E)) (hP : P ≠ ⊤) : ∃ θ : 𝓞 E, θ - intRestr σ θ ∉ P := by sorry

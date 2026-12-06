-- Prove2me | Theorems.hex_59.hex_6a.Thm_GlobalTheory_ThKUTrCont_continuous_of_entries
-- name    : GlobalTheory.ThKUTrCont.continuous_of_entries
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:16:42.251481+00:00
-- url     : https://prove2.me/theorems/596a708e-fb17-5858-9b8c-0acf5020a422
-- title:
--   Th KUTr Cont: continuous of entries
-- statement:
--   The Th KUTr Cont construction uses the continuous of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeUnitaryNormalForm.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeUnitaryNormalForm.lean#L12-L26

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_11.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUnitaryNormalForm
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
noncomputable section
open GlobalTheory GlobalTheory.ThKUTrCont
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThKUTrCont.continuous_of_entries {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} [IsTopologicalRing (AE F E)]
    (g : G →* UA σ J) (h : ∀ i j, ContinuousAt (fun x => mat (g x) i j) 1) : Continuous g := by sorry

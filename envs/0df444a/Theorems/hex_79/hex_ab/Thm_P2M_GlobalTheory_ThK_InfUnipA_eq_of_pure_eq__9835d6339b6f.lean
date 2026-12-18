-- Prove2me | Theorems.hex_79.hex_ab.Thm_P2M_GlobalTheory_ThK_InfUnipA_eq_of_pure_eq__9835d6339b6f
-- name    : P2M_GlobalTheory_ThK_InfUnipA_eq_of_pure_eq__9835d6339b6f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T11:58:28.505636+00:00
-- url     : https://prove2.me/theorems/79aba4ea-5461-584b-ae3f-8e2b83129df6
-- title:
--   P2 M Global Theory Th K Inf Unip A eq of pure eq  9835d6339b6f: P2 M Global Theory Th K Inf Unip A eq of pure eq  9835d6339b6f
-- statement:
--   The P2 M Global Theory Th K Inf Unip A eq of pure eq  9835d6339b6f construction uses the P2 M Global Theory Th K Inf Unip A eq of pure eq  9835d6339b6f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalPartTheta.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalPartTheta.lean#L17-L25

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_28.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalInvarianceFirstOfHyp
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_e1.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerExtension
import Definitions.hex_95.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartTheta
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.InfUnipA
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_ThK_InfUnipA_eq_of_pure_eq__9835d6339b6f {κ : Type} [Fintype κ] {f f' : SInf F κ} {φ : ∀ v : Pl F, (κ → Fv F v) → ℂ}
    (h0 : ∀ v, φ v ≠ 0) (hstd : ∀ᶠ v in cofinite, φ v = Set.indicator {x | ∀ i, x i ∈ v.adicCompletionIntegers F} 1)
    (h : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f' φ) : f = f' := by sorry

alias «GlobalTheory».«ThK».«InfUnipA».«eq_of_pure_eq'» := P2M_GlobalTheory_ThK_InfUnipA_eq_of_pure_eq__9835d6339b6f

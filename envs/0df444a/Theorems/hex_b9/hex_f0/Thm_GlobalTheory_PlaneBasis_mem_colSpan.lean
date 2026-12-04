-- Prove2me | Theorems.hex_b9.hex_f0.Thm_GlobalTheory_PlaneBasis_mem_colSpan
-- name    : GlobalTheory.PlaneBasis.mem_colSpan
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:13:09.517157+00:00
-- url     : https://prove2.me/theorems/b9f0b364-f6dd-5f06-aa33-5ceae3a823c0
-- title:
--   Plane Basis: mem col Span
-- statement:
--   The Plane Basis construction uses the mem col Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitPlaceBasisHyperbolicPlaneComplement.lean#L35-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitPlaceBasisHyperbolicPlaneComplement.lean#L35-L49

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceBasisHyperbolicPlaneComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
noncomputable section
open GlobalTheory GlobalTheory.PlaneBasis
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}

theorem GlobalTheory.PlaneBasis.mem_colSpan {M : Matrix (Fin n) (Fin n) (v.adicCompletion F)} {u : Fin n → v.adicCompletion F} :
    u ∈ Submodule.span (v.adicCompletionIntegers F) (Set.range fun i r => M r i) ↔
      ∃ w : Fin n → v.adicCompletion F, (∀ i, w i ∈ v.adicCompletionIntegers F) ∧ M *ᵥ w = u := by sorry

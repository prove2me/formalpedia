-- Prove2me | Theorems.hex_88.hex_0c.Thm_GlobalTheory_IndLineGL_MidColumn_twKer_detPair
-- name    : GlobalTheory.IndLineGL.MidColumn.twKer_detPair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:02:18.137499+00:00
-- url     : https://prove2.me/theorems/880cd543-3afb-5444-a2d6-8e85e3e3058a
-- title:
--   Mid Column: tw Ker det Pair
-- statement:
--   The Mid Column construction uses the tw Ker det Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicInductionColumnEquiv.lean#L164-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicInductionColumnEquiv.lean#L164-L172

import Mathlib
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_10.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedParabolicInductionReindexEquiv
import Definitions.hex_57.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacter
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicInductionColumnEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL GlobalTheory.IndLineGL.MidColumn
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IndLineGL.MidColumn.twKer_detPair {a a' : ℕ} {c : Bool → Fin 3 → Type} [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)]
    (f : ∀ i, (Σ j, c i j) ≃ Two (Fin a) (Fin a') i) (α₀ β₀ : kˣ →* ℂˣ) :
    twKer (detPair k a a' α₀ β₀) (relUnip k f) 1 = ⊥ := by sorry

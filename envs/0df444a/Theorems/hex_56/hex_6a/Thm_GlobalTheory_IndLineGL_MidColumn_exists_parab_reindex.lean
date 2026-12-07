-- Prove2me | Theorems.hex_56.hex_6a.Thm_GlobalTheory_IndLineGL_MidColumn_exists_parab_reindex
-- name    : GlobalTheory.IndLineGL.MidColumn.exists_parab_reindex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:02:10.052399+00:00
-- url     : https://prove2.me/theorems/566acb5f-3cdd-52e9-9ab2-205d13017333
-- title:
--   Mid Column: exists parab reindex
-- statement:
--   The Mid Column construction uses the exists parab reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicInductionColumnEquiv.lean#L47-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicInductionColumnEquiv.lean#L47-L63

import Mathlib
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_10.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedParabolicInductionReindexEquiv
import Definitions.hex_57.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacter
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicInductionColumnEquiv
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
variable {α : Type} [Fintype α] [LinearOrder α] {m m' : α → Type} [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
  [∀ a, Fintype (m' a)] [∀ a, DecidableEq (m' a)] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n']

theorem GlobalTheory.IndLineGL.MidColumn.exists_parab_reindex {e : (Σ a, m a) ≃ n} {e' : (Σ a, m' a) ≃ n'} (τ : ∀ a, m' a ≃ m a) (ψ : n' ≃ n)
    (h : ∀ a i, ψ (e' ⟨a, i⟩) = e ⟨a, τ a i⟩) (p : parab k e') :
    ∃ q : parab k e, (q : GL n k) = Units.map (Matrix.reindexAlgEquiv k k ψ).toMonoidHom (p : GL n' k) ∧
      leviProj k e q = leviMap k τ (leviProj k e' p) := by sorry

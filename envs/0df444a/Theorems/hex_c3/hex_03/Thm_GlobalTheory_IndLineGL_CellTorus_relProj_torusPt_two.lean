-- Prove2me | Theorems.hex_c3.hex_03.Thm_GlobalTheory_IndLineGL_CellTorus_relProj_torusPt_two
-- name    : GlobalTheory.IndLineGL.CellTorus.relProj_torusPt_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T17:00:42.158154+00:00
-- url     : https://prove2.me/theorems/c3039e1a-fc2e-56c3-826e-1bb6ffe28ad8
-- title:
--   Cell Torus: rel Proj torus Pt two
-- statement:
--   The Cell Torus construction uses the rel Proj torus Pt two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorTorusCharacter.lean#L136-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorTorusCharacter.lean#L136-L147

import Mathlib
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_4a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCentralScalarDistinctGeometricLemmaCells
import Definitions.hex_57.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacter
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL GlobalTheory.IndLineGL.CellTorus
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {m : ℕ} {b : Bool → Fin 3 → ℕ}

theorem GlobalTheory.IndLineGL.CellTorus.relProj_torusPt_two (g : ∀ j, (Σ i, Fin (b i j)) ≃ Fin (blk3 m j)) (t₁ t₂ : kˣ) (i : Bool) :
    relProj k g ⟨torusPt k m t₁ t₂, torusPt_mem g t₁ t₂⟩ 2 i =
      Matrix.GeneralLinearGroup.scalar (Fin (b i 2)) t₂ := by sorry

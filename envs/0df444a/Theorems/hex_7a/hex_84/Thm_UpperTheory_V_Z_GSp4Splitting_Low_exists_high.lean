-- Prove2me | Theorems.hex_7a.hex_84.Thm_UpperTheory_V_Z_GSp4Splitting_Low_exists_high
-- name    : UpperTheory.V.Z.GSp4Splitting.Low.exists_high
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:29:27.091224+00:00
-- url     : https://prove2.me/theorems/7a849f28-8db2-5239-9749-58def2204ca0
-- title:
--   Low: exists high
-- statement:
--   The Low construction uses the exists high property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/LowTypeB.lean#L20-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/LowTypeB.lean#L20-L63

import Definitions.hex_bd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LowTypeA
import Definitions.hex_dd.hex_6b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PTensorGK
import Definitions.hex_7c.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PTensorGl
import Definitions.hex_74.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PLieInv
import Definitions.hex_83.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LowTypeB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PositivityTheory.RgBcC.RealD PositivityTheory.Rg.Cz Formalism.REAL
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.GSp4Splitting UpperTheory.V.Z.GSp4Splitting.Low
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]

theorem UpperTheory.V.Z.GSp4Splitting.Low.exists_high {P : Type} [Fintype P] [DecidableEq P] (S₁ S₂ : Finset P) (hS : Disjoint S₁ S₂)
    (K : Fin n → Fin n → Module.End ℂ M) (ζ : TV n M P) (h0 : ζ ≠ 0)
    (hK : ∀ a b I, K a b (ζ I) = (∑ p ∈ S₂, if I p = b then ζ (Function.update I p a) else 0) -
      ∑ p ∈ S₁, if I p = a then ζ (Function.update I p b) else 0) :
    ∃ I, ζ I ≠ 0 ∧ KHighest (fun _ => true) K (∑ p ∈ S₂, ev (I p) - ∑ p ∈ S₁, ev (I p)) (ζ I) := by sorry

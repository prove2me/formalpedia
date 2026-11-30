-- Prove2me | Theorems.hex_b6.hex_1b.Thm_UpperTheory_V_Z_GSp4Splitting_Low_shape_eq
-- name    : UpperTheory.V.Z.GSp4Splitting.Low.shape_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:29:26.804404+00:00
-- url     : https://prove2.me/theorems/b61bc150-6ec2-5193-ada2-5078be384c02
-- title:
--   Low: shape eq
-- statement:
--   The Low construction uses the shape eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/LowTypeB.lean#L105-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/LowTypeB.lean#L105-L132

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

theorem UpperTheory.V.Z.GSp4Splitting.Low.shape_eq {P C : Type} [Fintype P] (col : P → C) (b : P → Fin n) (hb : IsTab col b) (A : P → Prop) [DecidablePred A]
    (hA : ∀ p q, col p = col q → A p → A q) (g : Fin n → ℤ) (hg : StrictMono g) (l : Fin n → ℤ) (v : Equiv.Perm (Fin n))
    (hl : ∀ i, l i = g (v i)) (w : Equiv.Perm (Fin n))
    (hw : ∀ i, l (w i) = ((univ.filter fun p => A p ∧ b p = i).card : ℤ) + (i : ℕ)) (i : Fin n) :
    g i = ((univ.filter fun p => A p ∧ b p = i).card : ℤ) + (i : ℕ) := by sorry

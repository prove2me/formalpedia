-- Prove2me | Theorems.hex_ce.hex_dc.Thm_UpperTheory_V_Z_GSp4Splitting_Low_cone_sets
-- name    : UpperTheory.V.Z.GSp4Splitting.Low.cone_sets
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:28:00.82068+00:00
-- url     : https://prove2.me/theorems/cedc399e-c160-5d12-9cd3-98c9adfd904b
-- title:
--   Low: cone sets
-- statement:
--   The Low construction uses the cone sets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/LowTypeA.lean#L47-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/LowTypeA.lean#L47-L56

import Definitions.hex_f7.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ConeWeightsNotSecondType
import Definitions.hex_f3.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_LiftCommEAt
import Definitions.hex_bd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LowTypeA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PositivityTheory.RgBcC.RealD PositivityTheory.Rg.Cz
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.GSp4Splitting UpperTheory.V.Z.GSp4Splitting.Low
variable {n : ℕ}

theorem UpperTheory.V.Z.GSp4Splitting.Low.cone_sets (A B : Finset (Fin n)) (hc : A.card = B.card) (h : ∀ x ∈ A, x ∉ B → ∀ y ∈ B, y ∉ A → x < y) :
    Cone (∑ x ∈ A, ev x - ∑ y ∈ B, ev y) := by sorry

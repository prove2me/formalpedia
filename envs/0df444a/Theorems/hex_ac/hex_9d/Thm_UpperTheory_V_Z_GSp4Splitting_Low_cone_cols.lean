-- Prove2me | Theorems.hex_ac.hex_9d.Thm_UpperTheory_V_Z_GSp4Splitting_Low_cone_cols
-- name    : UpperTheory.V.Z.GSp4Splitting.Low.cone_cols
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:28:10.48222+00:00
-- url     : https://prove2.me/theorems/ac9dd768-3981-567f-9b8f-221bfcaed894
-- title:
--   Low: cone cols
-- statement:
--   The Low construction uses the cone cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/LowTypeA.lean#L68-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/LowTypeA.lean#L68-L93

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

theorem UpperTheory.V.Z.GSp4Splitting.Low.cone_cols {P C : Type} [DecidableEq C] (col : P → C) (b I : P → Fin n) (S : Finset P)
    (hS : ∀ p q, col p = col q → p ∈ S → q ∈ S) (hb : IsTab col b) (hI : ∀ p q, col p = col q → I p = I q → p = q) :
    Cone (∑ p ∈ S, (ev (I p) - ev (b p))) ∧ Cone (∑ p ∈ S, (ev (b p).rev - ev (I p))) := by sorry

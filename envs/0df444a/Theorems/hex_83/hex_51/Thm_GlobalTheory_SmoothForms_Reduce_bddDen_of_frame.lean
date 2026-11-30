-- Prove2me | Theorems.hex_83.hex_51.Thm_GlobalTheory_SmoothForms_Reduce_bddDen_of_frame
-- name    : GlobalTheory.SmoothForms.Reduce.bddDen_of_frame
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:59:47.643207+00:00
-- url     : https://prove2.me/theorems/835194d7-1236-5d9c-b84e-b77775c83b26
-- title:
--   Reduce: bdd Den of frame
-- statement:
--   The Reduce construction uses the bdd Den of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/UnitaryReductionPolynomialHeightBound.lean#L291-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/UnitaryReductionPolynomialHeightBound.lean#L291-L326

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_2d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePartPreservesFormDetNormOne
import Definitions.hex_65.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitary
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_2c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryReductionPolynomialHeightBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms Matrix NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory GlobalTheory.SmoothForms GlobalTheory.SmoothForms.Reduce
variable {D : D7}

theorem GlobalTheory.SmoothForms.Reduce.bddDen_of_frame : ∀ (D : D7) (V : HSp D) (T : Set (GL (Fin V.rank) D.host.E)), T.Finite → ∃ d : ℕ, 0 < d ∧ ∀ (g γ : GA D V) (γ' : GL (Fin V.rank) D.host.E), ∀ Q ∈ T, GlobalTheory.Member.IsRat V γ γ' → (∀ j, (fun i => ((γ'⁻¹ * Q : GL (Fin V.rank) D.host.E) : Matrix (Fin V.rank) (Fin V.rank) D.host.E) i j) ∈ Formalism.L2.Pj.latG V g) → BddDen V d (γ * g) := by sorry

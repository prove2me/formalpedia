-- Prove2me | Theorems.hex_6a.hex_8f.Thm_GlobalTheory_UnitarySmVec_SmFam_deriv_dRep
-- name    : GlobalTheory.UnitarySmVec.SmFam.deriv_dRep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:19.368754+00:00
-- url     : https://prove2.me/theorems/6a8ffc9c-2b17-57a6-9613-d12e1b0a82a9
-- title:
--   Sm Fam: deriv d Rep
-- statement:
--   The Sm Fam construction uses the deriv d Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothVectorsSubspaceStableSobolevFormDeriv.lean#L238-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothVectorsSubspaceStableSobolevFormDeriv.lean#L238-L255

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnitarySmVec
open Filter Topology
variable {n : ℕ} {Hm : Mt n} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Mt n → (H →L[ℂ] H)}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem GlobalTheory.UnitarySmVec.SmFam.deriv_dRep (hu : IsUnit Hm.det) (hσ : IsURepOn (Formalism.QuantumDeterminants.UH Hm) σ) {c : ℝ → H} (hc : SmFam Hm σ c)
    {X : Mt n} (hX : X ∈ lieH Hm) :
    _root_.deriv (fun t => Formalism.L2.Theta.dRep σ X (c t)) 0 = Formalism.L2.Theta.dRep σ X (_root_.deriv c 0) := by sorry

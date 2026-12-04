-- Prove2me | Theorems.hex_81.hex_b2.Thm_GlobalTheory_UnitarySmVec_pr_conj
-- name    : GlobalTheory.UnitarySmVec.pr_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:47:57.100634+00:00
-- url     : https://prove2.me/theorems/81b2a424-9f84-55ec-91eb-40678882066d
-- title:
--   Unitary Sm Vec: pr conj
-- statement:
--   The Unitary Sm Vec construction uses the pr conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothVectorsSubspaceStableSobolevFormDeriv.lean#L105-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothVectorsSubspaceStableSobolevFormDeriv.lean#L105-L118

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
variable {n : ℕ} {Hm : Mt n}

theorem GlobalTheory.UnitarySmVec.pr_conj {g : Mt n} (hg : IsUnit g.det) : ∀ {k : ℕ} (Xs : Fin k → Mt n) (t : Fin k → ℝ),
    pr Xs t * g = g * pr (fun i => g⁻¹ * Xs i * g) t
  := by sorry

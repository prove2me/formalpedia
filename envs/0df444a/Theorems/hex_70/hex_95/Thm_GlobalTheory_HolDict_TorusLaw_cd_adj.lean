-- Prove2me | Theorems.hex_70.hex_95.Thm_GlobalTheory_HolDict_TorusLaw_cd_adj
-- name    : GlobalTheory.HolDict.TorusLaw.cd_adj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:22:08.507834+00:00
-- url     : https://prove2.me/theorems/70956ddb-2454-5973-b1e5-10f54400db0c
-- title:
--   Torus Law: cd adj
-- statement:
--   The Torus Law construction uses the cd adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusLawOfKilled.lean#L59-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusLawOfKilled.lean#L59-L84

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_6d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLawOfKilled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.TorusLaw
variable {n : ℕ}

theorem GlobalTheory.HolDict.TorusLaw.cd_adj {H x : Mt n} {q : ℕ} (h : OrthFr H q x) (v : Fin n → ℂ) :
    (cd x v)ᴴ * H = H * cd x (star v) := by sorry

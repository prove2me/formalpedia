-- Prove2me | Theorems.hex_cc.hex_27.Thm_GlobalTheory_DSId_PermK_wt_perm
-- name    : GlobalTheory.DSId.PermK.wt_perm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:42:52.716127+00:00
-- url     : https://prove2.me/theorems/cc277f6b-1363-5df6-a7b3-3a3a995e00ac
-- title:
--   Perm K: wt perm
-- statement:
--   The Perm K construction uses the wt perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SqIntIrrPerm.lean#L107-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SqIntIrrPerm.lean#L107-L118

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_db.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryGroupStructuresPermConjInvariantStatement
import Definitions.hex_0e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceTransposePow
import Definitions.hex_7c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqIntIrrPerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.DSId GlobalTheory.DSId.PermK
open GlobalTheory.Dec.FormF
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.DSId.PermK.wt_perm {ε : Fin n → Bool} (s : Equiv.Perm (Fin n)) {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    {μ : Fin n → ℝ} {v : H} (h : IsWtOn (Kset ε) σ μ v) :
    IsWtOn (Kset (ε ∘ s)) (fun g => σ (g.submatrix s.symm s.symm)) (μ ∘ s) v := by sorry

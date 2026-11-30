-- Prove2me | Theorems.hex_ad.hex_75.Thm_GlobalTheory_DSId_PermK_K_back
-- name    : GlobalTheory.DSId.PermK.K_back
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:30:12.221059+00:00
-- url     : https://prove2.me/theorems/ad753303-ec2f-5e86-9c13-024871028646
-- title:
--   Perm K: K back
-- statement:
--   The Perm K construction uses the K back property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SqIntIrrPerm.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SqIntIrrPerm.lean#L21-L24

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

theorem GlobalTheory.DSId.PermK.K_back {ε : Fin n → Bool} (s : Equiv.Perm (Fin n)) {g : Matrix (Fin n) (Fin n) ℂ} (h : g ∈ Kset (ε ∘ s)) :
    g.submatrix s.symm s.symm ∈ Kset ε := by sorry

-- Prove2me | Theorems.hex_62.hex_50.Thm_GlobalTheory_SphJet_FunRel_Rw_left
-- name    : GlobalTheory.SphJet.FunRel.Rw_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:05:23.246159+00:00
-- url     : https://prove2.me/theorems/625068fe-9bfb-57b5-abbe-97edc7ee581d
-- title:
--   Fun Rel: Rw left
-- statement:
--   The Fun Rel construction uses the Rw left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GlWordJetRelationsOfSchmidSystemJets.lean#L97-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GlWordJetRelationsOfSchmidSystemJets.lean#L97-L104

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_0f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HolomorphicLeftInvariantDerivativeCalculusNearOnStatement
import Definitions.hex_e1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlWordJetRelationsOfSchmidSystemJets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.SphJet GlobalTheory.SphJet.FunRel
variable {n : ℕ} (ε : Fin n → Bool) {B B' : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup B'] [NormedSpace ℂ B']

theorem GlobalTheory.SphJet.FunRel.Rw_left [CompleteSpace B] (Y : Matrix (Fin n) (Fin n) ℂ) (l : List (Fin n × Fin n))
    {g : Matrix (Fin n) (Fin n) ℂ → B} (h : AnalyticAt ℂ g 1) :
    (fun z => fderiv ℂ (Rw ε l g) z (Y * z)) =ᶠ[𝓝 1] Rw ε l (fun z => fderiv ℂ g z (Y * z)) := by sorry

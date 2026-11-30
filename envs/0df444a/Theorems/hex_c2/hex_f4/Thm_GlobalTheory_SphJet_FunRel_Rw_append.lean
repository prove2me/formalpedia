-- Prove2me | Theorems.hex_c2.hex_f4.Thm_GlobalTheory_SphJet_FunRel_Rw_append
-- name    : GlobalTheory.SphJet.FunRel.Rw_append
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:21:58.990563+00:00
-- url     : https://prove2.me/theorems/c2f45cde-a0de-5e0b-a0a3-1c37e2ce6f47
-- title:
--   Fun Rel: Rw append
-- statement:
--   The Fun Rel construction uses the Rw append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GlWordJetRelationsOfSchmidSystemJets.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GlWordJetRelationsOfSchmidSystemJets.lean#L18-L21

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

theorem GlobalTheory.SphJet.FunRel.Rw_append (l₁ l₂ : List (Fin n × Fin n)) (g : Matrix (Fin n) (Fin n) ℂ → B) :
    Rw ε (l₁ ++ l₂) g = Rw ε l₁ (Rw ε l₂ g) := by sorry

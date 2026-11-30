-- Prove2me | Theorems.hex_8e.hex_ac.Thm_Formalism_FourierDecayAlt_P_PBH_arel_sum
-- name    : Formalism.FourierDecayAlt.P.PBH.arel_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:09:07.117057+00:00
-- url     : https://prove2.me/theorems/8eacf29e-9997-5c91-94e0-168eea7376ba
-- title:
--   PBH: arel sum
-- statement:
--   The PBH construction uses the arel sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockRelationTwistedHeight.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockRelationTwistedHeight.lean#L56-L60

import Definitions.hex_fd.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableEmbeddingLevM
import Definitions.hex_33.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockRelationTwistedHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {T : V →ₗ[ℂ] V'}
  {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.FourierDecayAlt.P.PBH.arel_sum {ι : Type*} (s : Finset ι) {M : ι → Wd.SlopeTestRemainingChoices S (Pr V)} {M' : ι → Wd.SlopeTestRemainingChoices S (Pr V')}
    (h : ∀ i ∈ s, ARel T (M i) (M' i)) : ARel T (∑ i ∈ s, M i) (∑ i ∈ s, M' i) := by sorry

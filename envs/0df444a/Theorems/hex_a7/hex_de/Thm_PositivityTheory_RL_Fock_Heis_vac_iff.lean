-- Prove2me | Theorems.hex_a7.hex_de.Thm_PositivityTheory_RL_Fock_Heis_vac_iff
-- name    : PositivityTheory.RL.Fock.Heis.vac_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:06:06.604175+00:00
-- url     : https://prove2.me/theorems/a7deb98e-801c-5af9-a94a-74ffdf072220
-- title:
--   Heis: vac iff
-- statement:
--   The Heis construction uses the vac iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFock.lean#L465-L481
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFock.lean#L465-L481

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open PositivityTheory.RL.Fock.Heis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Type} [Fintype L] (H : Heis V L) [FiniteDimensional ℝ V]
variable {H}

theorem PositivityTheory.RL.Fock.Heis.vac_iff {s : V →L[ℝ] (L → ℂ)} (h0 : ∀ y, H.v (s y) = 0) (h1 : ∀ y, H.v (I • s y) = y)
    (h2 : ∀ k, H.v k = 0 → s (H.v (I • k)) = k) (f : 𝓢(V, ℂ)) :
    H.Vac f ↔ ∀ x y, fderiv ℝ f x y = 2 * Real.pi * ((H.lam (s y) x : ℝ) + I * (H.lam (I • s y) x : ℝ)) * f x := by sorry

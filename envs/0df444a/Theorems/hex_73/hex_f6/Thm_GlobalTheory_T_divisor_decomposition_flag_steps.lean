-- Prove2me | Theorems.hex_73.hex_f6.Thm_GlobalTheory_T_divisor_decomposition_flag_steps
-- name    : GlobalTheory.T.divisor_decomposition_flag_steps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:34:49.946482+00:00
-- url     : https://prove2.me/theorems/73f6bcd5-2566-59ab-bc3e-c6248f80b8e8
-- title:
--   T: divisor decomposition flag steps
-- statement:
--   The T construction uses the divisor decomposition flag steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DivisorDecompositionFlagStepsStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DivisorDecompositionFlagStepsStatement.lean#L11-L12

import Mathlib
import Definitions.hex_27.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DivisorDecompositionFlagSteps
import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_f6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetDivZero
import Definitions.hex_c0.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DivisorDecompositionFlagStepsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.divisor_decomposition_flag_steps : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (k : s.Comp) (μ : Fin N → ℤ), StrictAnti μ → ∃ (w : GlobalTheory.FlagAmple.Step S.Dw → ℕ) (c : (D.host.E →+* ℂ) → ℤ), (∀ x, 0 < w x) ∧ -∑ x : DV.Rt D.what₂.Tau N, μ x.2 • divOf (Φ.C k) (rootEx S.Dw (DV.tauEmb D x.1) x.2) = ∑ x : GlobalTheory.FlagAmple.Step S.Dw, (w x : ℤ) • -GlobalTheory.FlagAmple.detDiv (Φ.C k) x.1 (x.2.1 : ℕ) + ∑ τ : D.host.E →+* ℂ, c τ • GlobalTheory.FlagAmple.detDiv (Φ.C k) τ (S.Dw.mult τ) := by sorry

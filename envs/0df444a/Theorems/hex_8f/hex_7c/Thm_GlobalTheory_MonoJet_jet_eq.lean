-- Prove2me | Theorems.hex_8f.hex_7c.Thm_GlobalTheory_MonoJet_jet_eq
-- name    : GlobalTheory.MonoJet.jet_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:15:38.59732+00:00
-- url     : https://prove2.me/theorems/8f7c6cd1-56e3-5134-80bf-5220b8e0e6c2
-- title:
--   Mono Jet: jet eq
-- statement:
--   The Mono Jet construction uses the jet eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MonomialEqSumJet.lean#L114-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MonomialEqSumJet.lean#L114-L117

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_fa.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DerivationCoordinateChange
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_93.hex_27.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MonomialEqSumJet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MonoJet
open GlobalTheory.Proof.DirectionalDerivative GlobalTheory.IndefiniteRowSideFullHecke.PolynomialIntegralityJets MvPowerSeries
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) {N N' : ℕ}

theorem GlobalTheory.MonoJet.jet_eq {n : ℕ} (y : Fin n → Matrix (Fin N') (Fin N) D.host.E)
    (F : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]) :
    TaylorLogMetric.jet D lam y F = constantCoeff (derList D lam (List.ofFn y) F) := by sorry

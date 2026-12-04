-- Prove2me | Theorems.hex_8a.hex_12.Thm_GlobalTheory_LastSteps_mem_lamY_one
-- name    : GlobalTheory.LastSteps.mem_lamY_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:05:28.983386+00:00
-- url     : https://prove2.me/theorems/8a12445e-29e2-5968-ab4b-2c0d6856f441
-- title:
--   Last Steps: mem lam Y one
-- statement:
--   The Last Steps construction uses the mem lam Y one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemZmuOfPowPred.lean#L420-L427
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemZmuOfPowPred.lean#L420-L427

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
noncomputable section
open GlobalTheory GlobalTheory.LastSteps
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
  (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)

theorem GlobalTheory.LastSteps.mem_lamY_one {n : ℕ} {v : Sp E (n + 1)} : v ∈ LocE.lamY P (qOf P) n 1 (fun i => i + 1) ↔
    LinearMap.funLeft E E (Fin.castAdd 1) v ∈ stdAt E n P ∧ IntAt P ((qOf P : E)⁻¹ * v (Fin.last n)) := by sorry

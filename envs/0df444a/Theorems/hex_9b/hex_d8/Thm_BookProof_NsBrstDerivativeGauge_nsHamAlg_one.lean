-- Prove2me | Theorems.hex_9b.hex_d8.Thm_BookProof_NsBrstDerivativeGauge_nsHamAlg_one
-- name    : BookProof.NsBrstDerivativeGauge.nsHamAlg_one
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-21T12:06:40.701631+00:00
-- url     : https://prove2.me/theorems/9bd84019-217e-47e4-bd60-d4bea7d5fdfe
-- title:
--   `BookProof.NsBrstDerivativeGauge.nsHamAlg_one` (nu : ℂ) : nsHamAlg nu 1 = ∑ i : Fin 3, X (NSVar.uD i i)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNsBrstDerivativeGauge`.
--
--   `BookProof.NsBrstDerivativeGauge.nsHamAlg_one` (nu : ℂ) : nsHamAlg nu 1 = ∑ i : Fin 3, X (NSVar.uD i i)
--
--   Formalization note: Lean 4 identifier `BookProof.NsBrstDerivativeGauge.nsHamAlg_one`.

-- Generated from ChapterNsBrstDerivativeGauge.lean — theorem BookProof.NsBrstDerivativeGauge.nsHamAlg_one
import Definitions.hex_b9.hex_e9.Def_ChapterBRSTNilpotent
import Definitions.hex_16.hex_12.Def_ChapterQuantumGravityBrstCharge
import Definitions.hex_24.hex_8a.Def_ChapterNavierStokesGaugeY2
import Mathlib
import Definitions.hex_52.hex_97.Def_ChapterNsBrstDerivativeGauge
import Definitions.hex_b1.hex_5d.Def_ChapterF7
import Definitions.hex_22.hex_86.Def_ChapterNavierStokesGaugeY
open BookProof.ChapterF7
open BookProof.NavierStokesGaugeY
open BookProof.NsBrstDerivativeGauge



open MvPolynomial BookProof.BRSTNilpotent BookProof.QuantumGravityBrstCharge
open BookProof.NavierStokesGaugeY BookProof.NavierStokesGaugeY2

noncomputable section

theorem BookProof.NsBrstDerivativeGauge.nsHamAlg_one (nu : ℂ) : nsHamAlg nu 1 = ∑ i : Fin 3, X (NSVar.uD i i) := by sorry

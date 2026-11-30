-- Prove2me | Theorems.hex_69.hex_98.Thm_BookProof_NsBrstDerivativeGauge_glin_bos_apply_tmul
-- name    : BookProof.NsBrstDerivativeGauge.glin_bos_apply_tmul
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-21T12:08:10.973282+00:00
-- url     : https://prove2.me/theorems/699880da-7f44-49d9-a11c-310ab29d2fdf
-- title:
--   `BookProof.NsBrstDerivativeGauge.glin_bos_apply_tmul` (G : Fin 3 → Module.End ℂ NSAlg) (p : NSAlg) (w : nsGhostSpace) : glin (fun j => nsBos (G j)) nsChi (p ⊗ₜ[ℂ] w) = ∑ j : Fin 3,
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNsBrstDerivativeGauge`.
--
--   `BookProof.NsBrstDerivativeGauge.glin_bos_apply_tmul` (G : Fin 3 → Module.End ℂ NSAlg) (p : NSAlg) (w : nsGhostSpace) : glin (fun j => nsBos (G j)) nsChi (p ⊗ₜ[ℂ] w) = ∑ j : Fin 3, G j p ⊗ₜ[ℂ] nsGhostCre j w
--
--   Formalization note: Lean 4 identifier `BookProof.NsBrstDerivativeGauge.glin_bos_apply_tmul`.

-- Generated from ChapterNsBrstDerivativeGauge.lean — theorem BookProof.NsBrstDerivativeGauge.glin_bos_apply_tmul
import Definitions.hex_b9.hex_e9.Def_ChapterBRSTNilpotent
import Definitions.hex_16.hex_12.Def_ChapterQuantumGravityBrstCharge
import Definitions.hex_24.hex_8a.Def_ChapterNavierStokesGaugeY2
import Mathlib
import Definitions.hex_52.hex_97.Def_ChapterNsBrstDerivativeGauge
import Definitions.hex_22.hex_86.Def_ChapterNavierStokesGaugeY
open BookProof.NavierStokesGaugeY
open BookProof.NsBrstDerivativeGauge



open MvPolynomial BookProof.BRSTNilpotent BookProof.QuantumGravityBrstCharge
open BookProof.NavierStokesGaugeY BookProof.NavierStokesGaugeY2

noncomputable section

theorem BookProof.NsBrstDerivativeGauge.glin_bos_apply_tmul (G : Fin 3 → Module.End ℂ NSAlg) (p : NSAlg) (w : nsGhostSpace) :
    glin (fun j => nsBos (G j)) nsChi (p ⊗ₜ[ℂ] w)
      = ∑ j : Fin 3, G j p ⊗ₜ[ℂ] nsGhostCre j w := by sorry

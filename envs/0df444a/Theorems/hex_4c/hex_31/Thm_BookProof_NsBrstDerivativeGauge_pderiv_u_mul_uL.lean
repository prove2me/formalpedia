-- Prove2me | Theorems.hex_4c.hex_31.Thm_BookProof_NsBrstDerivativeGauge_pderiv_u_mul_uL
-- name    : BookProof.NsBrstDerivativeGauge.pderiv_u_mul_uL
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-21T12:06:00.47264+00:00
-- url     : https://prove2.me/theorems/4c316a67-0673-4a86-ad3c-4fa557619022
-- title:
--   `BookProof.NsBrstDerivativeGauge.pderiv_u_mul_uL` (m i : Fin 3) (q : NSAlg) : pderiv (NSVar.u m) (X (NSVar.uL i) * q) = X (NSVar.uL i) * pderiv (NSVar.u m) q
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNsBrstDerivativeGauge`.
--
--   `BookProof.NsBrstDerivativeGauge.pderiv_u_mul_uL` (m i : Fin 3) (q : NSAlg) : pderiv (NSVar.u m) (X (NSVar.uL i) * q) = X (NSVar.uL i) * pderiv (NSVar.u m) q
--
--   Formalization note: Lean 4 identifier `BookProof.NsBrstDerivativeGauge.pderiv_u_mul_uL`.

-- Generated from ChapterNsBrstDerivativeGauge.lean — theorem BookProof.NsBrstDerivativeGauge.pderiv_u_mul_uL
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

theorem BookProof.NsBrstDerivativeGauge.pderiv_u_mul_uL (m i : Fin 3) (q : NSAlg) :
    pderiv (NSVar.u m) (X (NSVar.uL i) * q) = X (NSVar.uL i) * pderiv (NSVar.u m) q := by sorry

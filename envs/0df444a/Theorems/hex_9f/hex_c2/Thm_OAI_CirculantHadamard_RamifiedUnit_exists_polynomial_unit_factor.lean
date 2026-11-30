-- Prove2me | Theorems.hex_9f.hex_c2.Thm_OAI_CirculantHadamard_RamifiedUnit_exists_polynomial_unit_factor
-- name    : OAI.CirculantHadamard.RamifiedUnit.exists_polynomial_unit_factor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T09:21:14.978669+00:00
-- url     : https://prove2.me/theorems/9fc28540-b4fe-49e0-8a76-083d663f1c51
-- title:
--   Normalizing an Eisenstein-type polynomial
-- statement:
--   Let $R$ be a domain and $f\in R[X]$ monic of degree $d>0$ with constant coefficient $a\ne0$ and $a\mid f_i$ for all $i<d$. Then there is $q\in R[X]$ with
--   $$
--   f=X^d+a\,(1+Xq).
--   $$
--
--   So below the leading term $f$ is $a$ times a polynomial with constant term one.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/LinearAlgebra/CirculantHadamard/RamifiedUnit.lean#L28-L57

import Mathlib
import Definitions.hex_ba.hex_8a.Def_CirculantHadamard
import Definitions.hex_05.hex_b1.Def_OAI_LinearAlgebra_CirculantHadamard_Basic
import Definitions.hex_2b.hex_35.Def_OAI_LinearAlgebra_CirculantHadamard_Witnesses
import Definitions.hex_d4.hex_29.Def_OAI_LinearAlgebra_CirculantHadamard_MatrixBridge
import Definitions.hex_ef.hex_0d.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicRing
import Definitions.hex_1d.hex_30.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicNorm
import Definitions.hex_c9.hex_96.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicProjection
import Definitions.hex_bd.hex_87.Def_OAI_LinearAlgebra_CirculantHadamard_LocalDVR
import Definitions.hex_9a.hex_08.Def_OAI_LinearAlgebra_CirculantHadamard_IntegerTwoLocal
import Definitions.hex_41.hex_e2.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicEvaluation
import Definitions.hex_62.hex_51.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicPolynomial
import Definitions.hex_8b.hex_3c.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedConjugation
import Definitions.hex_16.hex_50.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicIntegerEvaluation
import Definitions.hex_50.hex_53.Def_OAI_LinearAlgebra_CirculantHadamard_DyadicRemainder
import Definitions.hex_b8.hex_11.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedEisenstein

open OAI OAI.CirculantHadamard
universe uR uS
open Polynomial
variable {R : Type uR} {S : Type uS} [CommRing R] [IsDomain R]

theorem OAI.CirculantHadamard.RamifiedUnit.exists_polynomial_unit_factor (f : R[X]) (a : R) (ha : a ≠ 0)
    (hf : f.Monic) (hdeg : 0 < f.natDegree) (hzero : f.coeff 0 = a)
    (hcoeff : ∀ i < f.natDegree, a ∣ f.coeff i) :
    ∃ q : R[X], f = X ^ f.natDegree + C a * (1 + X * q) := by sorry

-- Prove2me | Theorems.hex_ca.hex_6e.Thm_OAI_CirculantHadamard_AlternatingLocalization_actual_local_character_association
-- name    : OAI.CirculantHadamard.AlternatingLocalization.actual_local_character_association
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T10:01:52.863998+00:00
-- url     : https://prove2.me/theorems/ca6e68f3-310c-4da8-8184-3a40b766b13f
-- title:
--   Character values at rho and at one agree locally up to residue one
-- statement:
--   Let $f:A_0\to R$ be a ring homomorphism, $\mathfrak m$ a maximal ideal of $R$, and $p$ a prime with $p\in\mathfrak m$. Assume the localization $A$ of $A_0$ at $f^{-1}(\mathfrak m)$ is a characteristic-zero DVR with maximal ideal $(p)$. Let $\rho\in R$ be a root of $\Phi_p$, $n=p^{e+1}$, $c$ an integer that is a unit in $A$, and $F,K\in A_0[\mathbb Z/n]$ with $FK=p^{e+1}c$. Then in $R_{\mathfrak m}$
--   $$
--   F(\rho)=w\cdot F(1)
--   $$
--   for a unit $w$ of $R_{\mathfrak m}$ with residue $1$, where $F(\rho)=\sum_aF(a)\rho^{a}$ and $F(1)=\sum_aF(a)$ are evaluated through $f$.
--
--   This transports the abstract local comparison to the concrete coefficient rings.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/LinearAlgebra/CirculantHadamard/AlternatingLocalization.lean#L345-L436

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
import Definitions.hex_9c.hex_b3.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedLocal
import Definitions.hex_ea.hex_84.Def_OAI_LinearAlgebra_CirculantHadamard_OrderHalving
import Definitions.hex_7b.hex_37.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryBlocks
import Definitions.hex_ed.hex_7f.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryCoefficients
import Definitions.hex_01.hex_5e.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicRings
import Definitions.hex_79.hex_77.Def_OAI_LinearAlgebra_CirculantHadamard_PrimeComponents
import Definitions.hex_e9.hex_ea.Def_OAI_LinearAlgebra_CirculantHadamard_PrimeCharacterEvaluations
import Definitions.hex_4e.hex_6c.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryEvaluation
import Definitions.hex_a1.hex_f9.Def_OAI_LinearAlgebra_CirculantHadamard_LocalizationMaps
import Definitions.hex_7e.hex_a2.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryLocalization
import Definitions.hex_0f.hex_b0.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryLocalRing
import Definitions.hex_c4.hex_c9.Def_OAI_LinearAlgebra_CirculantHadamard_AlternatingProducts
import Definitions.hex_0a.hex_6a.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryProductTransport
import Definitions.hex_fc.hex_46.Def_OAI_LinearAlgebra_CirculantHadamard_FirstOrderResidue
import Definitions.hex_53.hex_b8.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryResidue
import Definitions.hex_4c.hex_6c.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryLocalFamily
import Definitions.hex_38.hex_0b.Def_OAI_LinearAlgebra_CirculantHadamard_ResidueOneAssociation
import Definitions.hex_dc.hex_ec.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicLocalBase
import Definitions.hex_4a.hex_01.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicAwayLocal
import Definitions.hex_3a.hex_09.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicProjectionPolynomial
import Definitions.hex_d2.hex_2d.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicEvaluationAt
import Definitions.hex_55.hex_83.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicProjection
import Definitions.hex_4f.hex_40.Def_OAI_LinearAlgebra_CirculantHadamard_LocalComparison
import Definitions.hex_7b.hex_08.Def_OAI_LinearAlgebra_CirculantHadamard_CoefficientEvaluation
import Definitions.hex_cb.hex_10.Def_OAI_LinearAlgebra_CirculantHadamard_AlternatingLocalization

open OAI OAI.CirculantHadamard OAI.CirculantHadamard.AlternatingLocalization
universe uR uK uAZero uS uL uI uk
open scoped BigOperators
open CyclicRing
variable {A₀ : Type uAZero} {R : Type uR} [CommRing A₀] [CommRing R]

theorem OAI.CirculantHadamard.AlternatingLocalization.actual_local_character_association
    (f : A₀ →+* R) (m : MaximalSpectrum R)
    [IsDomain (AtComap f m)] [CharZero (AtComap f m)]
    [IsDiscreteValuationRing (AtComap f m)]
    (p : ℕ) [NeZero p] (hp : p.Prime) (hpm : (p : R) ∈ m.asIdeal)
    (hmax : IsLocalRing.maximalIdeal (AtComap f m) =
      Ideal.span {(p : AtComap f m)})
    (rho : R) (hrho : rho ^ p = 1)
    (hroot : (Polynomial.cyclotomic p R).eval rho = 0)
    (n e c : ℕ) [NeZero n] (hn : n = p ^ (e + 1))
    (hrhon : rho ^ n = 1) (hc : IsUnit (c : AtComap f m))
    (F K : Elem A₀ n)
    (hFK : F * K = scalar n ((p : A₀) ^ (e + 1) * (c : A₀))) :
    LocalComparison.ResidueOneAssociated (IsLocalRing.residue (AtMaximal R m))
      (algebraMap R (AtMaximal R m)
        (evaluate f (CyclicPolynomial.powerCharacter n rho hrhon) F))
      (algebraMap R (AtMaximal R m) (evaluate f 1 F)) := by sorry

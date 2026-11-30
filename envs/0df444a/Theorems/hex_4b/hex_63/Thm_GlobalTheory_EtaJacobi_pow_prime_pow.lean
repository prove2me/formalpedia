-- Prove2me | Theorems.hex_4b.hex_63.Thm_GlobalTheory_EtaJacobi_pow_prime_pow
-- name    : GlobalTheory.EtaJacobi.pow_prime_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:04:01.582778+00:00
-- url     : https://prove2.me/theorems/4b63dc19-cc34-5190-945b-27997fbdde3b
-- title:
--   Eta Jacobi: pow prime pow
-- statement:
--   The Eta Jacobi construction uses the pow prime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EtaEqJacobiSym.lean#L20-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EtaEqJacobiSym.lean#L20-L38

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_77.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaEqJacobiSym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open scoped Pointwise
open GlobalTheory GlobalTheory.EtaJacobi

theorem GlobalTheory.EtaJacobi.pow_prime_pow {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (hp : p ≠ 2)
    (m : ℤ) (x : k) (hx : x ^ 2 = (m : k)) (f : ℕ) :
    x ^ (p ^ f) = ((legendreSym p m ^ f : ℤ) : k) * x := by sorry

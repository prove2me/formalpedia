-- Prove2me | Theorems.hex_8c.hex_c2.Thm_GlobalTheory_AfPZero_exists_prime
-- name    : GlobalTheory.AfPZero.exists_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:45:28.857531+00:00
-- url     : https://prove2.me/theorems/8cc2d59e-3f64-5ba6-8cde-42beccc232e1
-- title:
--   Af PZero: exists prime
-- statement:
--   The Af PZero construction uses the exists prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleAwayFromPEqZeroOfDivisibleCoprime.lean#L46-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleAwayFromPEqZeroOfDivisibleCoprime.lean#L46-L66

import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_c9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqPowOfModEqSim
import Definitions.hex_31.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleAwayFromPEqZeroOfDivisibleCoprime
import Theorems.hex_6b.hex_90.Thm_GlobalTheory_Ex_OneGen_exists_prime
import Theorems.hex_ca.hex_ae.Thm_GlobalTheory_SS_MaxUnr_exists_prime
import Theorems.hex_d6.hex_b5.Thm_GlobalTheory_SpecialAmple_exists_prime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes
open ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct
open scoped TensorProduct
noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open scoped RestrictedProduct
open GlobalTheory GlobalTheory.AfPZero
open GlobalTheory.LKTrip GlobalTheory.LKGeo

theorem GlobalTheory.AfPZero.exists_prime (p : ℕ) [Fact p.Prime] (v : AwayP p) :
    ∃ l : ℕ, l.Prime ∧ l.Coprime p ∧ (l : ℤ) ∈ v.1.asIdeal := by sorry

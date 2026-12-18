-- Prove2me | Theorems.hex_ba.hex_22.Thm_GlobalTheory_TransvZeros_mem_minimalPrimes_of_le_sup_sq
-- name    : GlobalTheory.TransvZeros.mem_minimalPrimes_of_le_sup_sq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:29:23.541592+00:00
-- url     : https://prove2.me/theorems/ba222470-0cdf-5996-9632-804d9e82c0c5
-- title:
--   Transv Zeros: mem minimal Primes of le sup sq
-- statement:
--   The Transv Zeros construction uses the mem minimal Primes of le sup sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteComplexPointsTransversalZeros.lean#L14-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteComplexPointsTransversalZeros.lean#L14-L47

import Mathlib
import Definitions.hex_33.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FRatioSelf
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffCoverSpec
import Definitions.hex_f9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteComplexPointsTransversalZeros
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TransvZeros

theorem GlobalTheory.TransvZeros.mem_minimalPrimes_of_le_sup_sq {A : Type} [CommRing A] {I m : Ideal A} [hm : m.IsMaximal]
    (hfg : m.FG) (hI : I ≤ m) (hsq : m ≤ I ⊔ m ^ 2) : m ∈ I.minimalPrimes := by sorry

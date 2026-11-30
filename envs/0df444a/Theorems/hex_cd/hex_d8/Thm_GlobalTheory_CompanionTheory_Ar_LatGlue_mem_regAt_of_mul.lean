-- Prove2me | Theorems.hex_cd.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_LatGlue_mem_regAt_of_mul
-- name    : GlobalTheory.CompanionTheory.Ar.LatGlue.mem_regAt_of_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:05:32.374842+00:00
-- url     : https://prove2.me/theorems/cdd80c44-5adc-4c0d-a111-2758da16674a
-- title:
--   Lat Glue: mem reg At of mul
-- statement:
--   The Lat Glue construction uses the mem reg At of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeGlueOverPrimes.lean#L55-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeGlueOverPrimes.lean#L55-L66

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_a5.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeGlueOverPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatGlue
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {E : Type} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.LatGlue.mem_regAt_of_mul [CharZero Ω] (q : Cpt ξ) {m' m : ℕ} (hm : m ≠ 0) (hd : m' ∣ m)
    (hu : ∀ n : ℕ, n.Prime → n ∣ m → ¬ InFibre ξ n q) {a : Ω} (ha : (m' : Ω) * a ∈ regAt ξ q) :
    a ∈ regAt ξ q := by sorry

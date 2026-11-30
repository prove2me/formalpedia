-- Prove2me | Theorems.hex_d7.hex_c8.Thm_GlobalTheory_CoordDiv_dvd_of_eq
-- name    : GlobalTheory.CoordDiv.dvd_of_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:16:51.111335+00:00
-- url     : https://prove2.me/theorems/d7c8ba8a-41bc-4d8e-8a56-5ddd54c5900f
-- title:
--   Coord Div: dvd of eq
-- statement:
--   The Coord Div construction uses the dvd of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/CoordDivisible.lean#L34-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/CoordDivisible.lean#L34-L48

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_f0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CoordDivisible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CoordDiv
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.CoordDiv.dvd_of_eq (x : 𝓞 F) (N : ℕ) (hN : 0 < N) (e : FiniteAdeleRing (𝓞 F) F)
    (he : e ∈ intAdeles F)
    (h : algebraMap F (FiniteAdeleRing (𝓞 F) F) (x : F) = (N : FiniteAdeleRing (𝓞 F) F) * e) :
    ∃ a : 𝓞 F, x = (N : 𝓞 F) * a := by sorry

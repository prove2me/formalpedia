-- Prove2me | Theorems.hex_66.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_rank_eq_78d6d9be5d6e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_rank_eq_78d6d9be5d6e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:23:52.429238+00:00
-- url     : https://prove2.me/theorems/663b71be-ba58-5db5-9db3-315ec447aaa9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Rat Noether Frame rank eq 78d6d9be5d6e: P2 M Ground Theory Heights  Heights Hilbert Samuel Rat Noether Frame rank eq 78d6d9be5d6e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Rat Noether Frame rank eq 78d6d9be5d6e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Rat Noether Frame rank eq 78d6d9be5d6e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRatNoetherFrame.lean#L171-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRatNoetherFrame.lean#L171-L215

import Mathlib
import Definitions.hex_8e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRatNoetherFrame
import Definitions.hex_e8.hex_8e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodA
import Definitions.hex_8e.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodB
import Definitions.hex_0b.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodE
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_d6.hex_f6.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRat
import Definitions.hex_2e.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatNoetherFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.RatNoetherFrame
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_rank_eq_78d6d9be5d6e {κ : Type} [Fintype κ] (x : Ix κ → Ω) (D : ℕ)
    (h : IsArithVar (ι := GlobalTheory κ) (coordIdeal ℤ x) (D + 1)) {r : ℕ} (L : Fin r → Ix κ → ℚ)
    (hind : AlgebraicIndependent ℚ (forms (fun j => Polynomial.C (x j) * Polynomial.X) L))
    (hint : ∀ t, IntOver ℚ (forms (fun j => Polynomial.C (x j) * Polynomial.X) L)
      (Polynomial.C (x t) * Polynomial.X)) :
    r = D + 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RatNoetherFrame».«rank_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_rank_eq_78d6d9be5d6e

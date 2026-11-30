-- Prove2me | Theorems.hex_86.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_cons_pot_top_b9210ebfb8cb
-- name    : P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_cons_pot_top_b9210ebfb8cb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:41:33.366284+00:00
-- url     : https://prove2.me/theorems/863d1fb6-2323-4630-817e-b8c7a483cf46
-- title:
--   P2 M Ground Theory Heights  Heights Inter Diagonal Fibre Fubini cons pot top b9210ebfb8cb: P2 M Ground Theory Heights  Heights Inter Diagonal Fibre Fubini cons pot top b9210ebfb8cb
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Diagonal Fibre Fubini cons pot top b9210ebfb8cb construction uses the P2 M Ground Theory Heights  Heights Inter Diagonal Fibre Fubini cons pot top b9210ebfb8cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDiagFibreFubini.lean#L57-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDiagFibreFubini.lean#L57-L65

import Mathlib
import Definitions.hex_b1.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StWWFibrePoly
import Definitions.hex_0a.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreMoment
import Definitions.hex_e2.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreFubini
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MeasureTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.DiagonalFibreFubini
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_cons_pot_top_b9210ebfb8cb (D k : ℕ) (hk : 1 ≤ k) (X₀ X₁ A₀ : HermLine ι) :
    pot (Fin.cons X₀ (mix (2 * k - 1) X₁ A₀ : Fin D → HermLine ι) : Fin (D + 1) → HermLine ι) =
      wwLinPot X₀ X₁ A₀ k topCoef := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«DiagonalFibreFubini».«cons_pot_top» := P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_cons_pot_top_b9210ebfb8cb

-- Prove2me | Theorems.hex_79.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatioFieldDeg_projDeg_eq_995d76f81124
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatioFieldDeg_projDeg_eq_995d76f81124
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:24:36.366206+00:00
-- url     : https://prove2.me/theorems/79e7eb54-6042-5a4b-9088-4c4b783cc9ff
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Ratio Field Deg proj Deg eq 995d76f81124: P2 M Ground Theory Heights  Heights Hilbert Samuel Ratio Field Deg proj Deg eq 995d76f81124
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Ratio Field Deg proj Deg eq 995d76f81124 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Ratio Field Deg proj Deg eq 995d76f81124 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRatioFieldDeg.lean#L53-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRatioFieldDeg.lean#L53-L81

import Mathlib
import Definitions.hex_8a.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRatioFieldDeg
import Definitions.hex_13.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatioFieldDeg
import Theorems.hex_ff.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_TraceNormBounds_projDeg_eq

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
open GroundTheory.Heights₂.Heights.HilbertSamuel.RatioFieldDeg
variable {ι : Type}
variable (I : Ideal (MvPolynomial ι ℤ)) [IsDomain (MvPolynomial ι ℤ ⧸ I)]
variable [CharZero (FractionRing (MvPolynomial ι ℤ ⧸ I))]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatioFieldDeg_projDeg_eq_995d76f81124 {E : Type} [Field E] [CharZero E] (u : ι → E) (hu : coordIdeal ℤ u = I) {D : ℕ}
    (e : Fin (D + 1) → ι) :
    projDeg u e = IntermediateField.relfinrank (ratField I e) (ratField I id) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RatioFieldDeg».«projDeg_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatioFieldDeg_projDeg_eq_995d76f81124

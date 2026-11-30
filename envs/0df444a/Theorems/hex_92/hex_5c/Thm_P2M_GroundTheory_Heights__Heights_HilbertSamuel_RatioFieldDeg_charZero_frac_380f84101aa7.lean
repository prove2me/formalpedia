-- Prove2me | Theorems.hex_92.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatioFieldDeg_charZero_frac_380f84101aa7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatioFieldDeg_charZero_frac_380f84101aa7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:24:16.716308+00:00
-- url     : https://prove2.me/theorems/925cdbd8-087f-5229-98f1-2cd2f030cb1a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Ratio Field Deg char Zero frac 380f84101aa7: P2 M Ground Theory Heights  Heights Hilbert Samuel Ratio Field Deg char Zero frac 380f84101aa7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Ratio Field Deg char Zero frac 380f84101aa7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Ratio Field Deg char Zero frac 380f84101aa7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRatioFieldDeg.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRatioFieldDeg.lean#L31-L39

import Mathlib
import Definitions.hex_8a.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRatioFieldDeg
import Definitions.hex_13.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatioFieldDeg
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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatioFieldDeg_charZero_frac_380f84101aa7 {E : Type} [Field E] [CharZero E] (u : ι → E) (I : Ideal (MvPolynomial ι ℤ))
    (hu : coordIdeal ℤ u = I) [IsDomain (MvPolynomial ι ℤ ⧸ I)] :
    CharZero (FractionRing (MvPolynomial ι ℤ ⧸ I)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RatioFieldDeg».«charZero_frac» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatioFieldDeg_charZero_frac_380f84101aa7

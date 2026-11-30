-- Prove2me | Theorems.hex_a3.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_NormalModelPlace_isPrime_map_curve_0653125c7e3e
-- name    : P2M_GroundTheory_Heights__Heights_NormalModelPlace_isPrime_map_curve_0653125c7e3e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:35:11.374228+00:00
-- url     : https://prove2.me/theorems/a38f5ae1-1087-5440-9f98-39ad2295aa27
-- title:
--   P2 M Ground Theory Heights  Heights Normal Model Place is Prime map curve 0653125c7e3e: P2 M Ground Theory Heights  Heights Normal Model Place is Prime map curve 0653125c7e3e
-- statement:
--   The P2 M Ground Theory Heights  Heights Normal Model Place is Prime map curve 0653125c7e3e construction uses the P2 M Ground Theory Heights  Heights Normal Model Place is Prime map curve 0653125c7e3e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PNormalModelPlace.lean#L91-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PNormalModelPlace.lean#L91-L97

import Mathlib
import Definitions.hex_b6.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StNormalModelPlace
import Definitions.hex_b2.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalModelPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.NormalModelPlace
variable {n : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)} (M : IndefiniteRowSideFullHecke.ComplexSets.NormalModel J) (w : Fin n ⊕ Fin M.m → ℂ)

theorem P2M_GroundTheory_Heights__Heights_NormalModelPlace_isPrime_map_curve_0653125c7e3e (hJ : J.IsPrime) (hw : w ∈ IndefiniteRowSideFullHecke.ComplexSets.zeroSetIn M.ideal) :
    (J.map (algebraMap (MvPolynomial (Fin n) ℂ)
      (Localization.AtPrime (RingHom.ker (eval (IndefiniteRowSideFullHecke.ComplexSets.firstCoords w) :
        MvPolynomial (Fin n) ℂ →+* ℂ))))).IsPrime := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NormalModelPlace».«isPrime_map_curve» := P2M_GroundTheory_Heights__Heights_NormalModelPlace_isPrime_map_curve_0653125c7e3e

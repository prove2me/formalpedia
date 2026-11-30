-- Prove2me | Theorems.hex_bd.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_ringHom_complex_ker_eq_of_isPrime_116c2597b974
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_ringHom_complex_ker_eq_of_isPrime_116c2597b974
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:40:23.848043+00:00
-- url     : https://prove2.me/theorems/bdf47cf6-60bb-5fe0-9cba-eea22ea828dc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel exists ring Hom complex ker eq of is Prime 116c2597b974: P2 M Ground Theory Heights  Heights Hilbert Samuel exists ring Hom complex ker eq of is Prim
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel exists ring Hom complex ker eq of is Prime 116c2597b974 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel exists ring Hom complex ker eq of is Prime 116c2597b974 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullConeNull.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullConeNull.lean#L12-L27

import Mathlib
import Definitions.hex_a8.hex_3a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullConeNull
import Definitions.hex_26.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_GenericComplexPoint
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullConeNull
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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial Cardinal
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_ringHom_complex_ker_eq_of_isPrime_116c2597b974 {σ : Type} [Finite σ] (P : Ideal (MvPolynomial σ ℚ))
    [P.IsPrime] : ∃ φ : MvPolynomial σ ℚ →+* ℂ, ∀ f, φ f = 0 ↔ f ∈ P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«exists_ringHom_complex_ker_eq_of_isPrime» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_ringHom_complex_ker_eq_of_isPrime_116c2597b974

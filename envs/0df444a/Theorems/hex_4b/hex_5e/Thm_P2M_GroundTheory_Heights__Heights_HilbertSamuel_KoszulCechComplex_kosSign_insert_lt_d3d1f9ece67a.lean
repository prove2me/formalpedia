-- Prove2me | Theorems.hex_4b.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosSign_insert_lt_d3d1f9ece67a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosSign_insert_lt_d3d1f9ece67a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:03:26.483474+00:00
-- url     : https://prove2.me/theorems/4b5ef693-b94d-5e08-8df7-95223d54156d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex kos Sign insert lt d3d1f9ece67a: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex kos Sign insert lt d3d1f9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex kos Sign insert lt d3d1f9ece67a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex kos Sign insert lt d3d1f9ece67a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechComplex.lean#L313-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechComplex.lean#L313-L318

import Mathlib
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_04.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechComplex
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
set_option linter.unusedSectionVars false
open KoszulCech GenTwistGenerated
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosSign_insert_lt_d3d1f9ece67a {R : ℕ} {J : Finset (Fin R)} {a b : Fin R} (ha : a ∉ J) (hab : a < b) :
    kosSign (insert a J) b = -kosSign J b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCechComplex».«kosSign_insert_lt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosSign_insert_lt_d3d1f9ece67a

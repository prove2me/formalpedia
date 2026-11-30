-- Prove2me | Theorems.hex_63.hex_65.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosCech_kosD_4e22b53ef573
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosCech_kosD_4e22b53ef573
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:03:21.090214+00:00
-- url     : https://prove2.me/theorems/6365f352-8197-5bd0-a9af-602e5e06d5db
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex kos Cech kos D 4e22b53ef573: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex kos Cech kos D 4e22b53ef573
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex kos Cech kos D 4e22b53ef573 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex kos Cech kos D 4e22b53ef573 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechComplex.lean#L293-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechComplex.lean#L293-L311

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosCech_kosD_4e22b53ef573 {V : Ideal (MRingOver S ι)} {R : ℕ} {z : Fin R → KH.CechC S ι (MRingOver S ι ⧸ V) 0}
    (hz : ∀ j, KH.cechD S ι (MRingOver S ι ⧸ V) 0 (z j) = 0) (p n : ℕ) (φ : KosC S ι V R (p + 1) n) :
    kosCech S ι V R p n (kosD z p n φ) = kosD z p (n + 1) (kosCech S ι V R (p + 1) n φ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCechComplex».«kosCech_kosD» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosCech_kosD_4e22b53ef573

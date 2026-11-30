-- Prove2me | Theorems.hex_aa.hex_50.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenKoszulStep_subsingleton_cechHc_iff_dcca41c65f30
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenKoszulStep_subsingleton_cechHc_iff_dcca41c65f30
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:13:10.378356+00:00
-- url     : https://prove2.me/theorems/aa504636-e409-5aea-90d2-0d823a3ef990
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Koszul Step subsingleton cech Hc iff dcca41c65f30: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Koszul Step subsingleton cech Hc iff dc
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Koszul Step subsingleton cech Hc iff dcca41c65f30 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Koszul Step subsingleton cech Hc iff dcca41c65f30 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenKoszulStep.lean#L20-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenKoszulStep.lean#L20-L33

import Mathlib
import Definitions.hex_d9.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenKoszulStep
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
import Definitions.hex_bd.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCechExact
import Definitions.hex_11.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDoubleComplexVanish
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_4b.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenKoszulStep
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry KoszulCech
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenKoszulStep
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)]
  [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenKoszulStep_subsingleton_cechHc_iff_dcca41c65f30 {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
    [IsScalarTower S (MRingOver S ι) M] (𝓜 : (K → ℤ) → Submodule S M) (c : K → ℤ) (n : ℕ) :
    Subsingleton (KH.cechHc ι 𝓜 c (n + 1)) ↔
      ∀ x ∈ KH.cechCc ι 𝓜 c (n + 1), KH.cechD S ι M (n + 1) x = 0 →
        ∃ y ∈ KH.cechCc ι 𝓜 c n, KH.cechD S ι M n y = x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenKoszulStep».«subsingleton_cechHc_iff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenKoszulStep_subsingleton_cechHc_iff_dcca41c65f30

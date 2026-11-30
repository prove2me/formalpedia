-- Prove2me | Theorems.hex_93.hex_24.Thm_CrystallineSemistableComparison_Pb_EtaleIntegralityFacts_exists_integral_nbhd
-- name    : CrystallineSemistableComparison.Pb.EtaleIntegralityFacts.exists_integral_nbhd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:26:37.634879+00:00
-- url     : https://prove2.me/theorems/932479d5-20d0-5228-8914-f163c38a99e5
-- title:
--   Etale Integrality Facts: exists integral nbhd
-- statement:
--   The Etale Integrality Facts construction uses the exists integral nbhd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/ExistsIntegralNbhd.lean#L14-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/ExistsIntegralNbhd.lean#L14-L45

import Mathlib
import Definitions.hex_37.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ExistsIntegralNbhd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.EtaleIntegralityFacts
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

theorem CrystallineSemistableComparison.Pb.EtaleIntegralityFacts.exists_integral_nbhd {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
    [Smooth q]
    (hE : ∀ (A : Type) [CommRing A] [Algebra K A] [Algebra.Smooth K A] (p : Ideal A) [p.IsPrime],
      ∃ r ∉ p, ∀ (S : Type) [CommRing S] [Algebra A S] [IsLocalization.Away r S], IsDomain S)
    (x : X) : ∃ W : X.Opens, x ∈ W ∧ IsIntegral W := by sorry

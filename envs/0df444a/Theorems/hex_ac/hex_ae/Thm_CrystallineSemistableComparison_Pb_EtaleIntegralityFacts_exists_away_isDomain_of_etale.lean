-- Prove2me | Theorems.hex_ac.hex_ae.Thm_CrystallineSemistableComparison_Pb_EtaleIntegralityFacts_exists_away_isDomain_of_etale
-- name    : CrystallineSemistableComparison.Pb.EtaleIntegralityFacts.exists_away_isDomain_of_etale
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:21:52.333219+00:00
-- url     : https://prove2.me/theorems/acaed2df-c6c0-4e1c-a685-6ffefc1f2f25
-- title:
--   Etale Integrality Facts: exists away is Domain of etale
-- statement:
--   The Etale Integrality Facts construction uses the exists away is Domain of etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/ExistsTmulOneEqOfIsIntegral.lean#L40-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/ExistsTmulOneEqOfIsIntegral.lean#L40-L118

import Mathlib
import Definitions.hex_39.hex_fb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ExistsTmulOneEqOfIsIntegral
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
open TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.EtaleIntegralityFacts

theorem CrystallineSemistableComparison.Pb.EtaleIntegralityFacts.exists_away_isDomain_of_etale {P A : Type} [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    [CommRing A] [Algebra P A] [Algebra.Etale P A] (q : Ideal A) [q.IsPrime] :
    ∃ g ∉ q, IsDomain (Localization.Away g) := by sorry

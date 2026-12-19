-- Prove2me | Theorems.hex_96.hex_c9.Thm_P2M_period_ring_base_base_fixed__60a7ba633e9a
-- name    : P2M_period_ring_base_base_fixed__60a7ba633e9a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:33:50.286952+00:00
-- url     : https://prove2.me/theorems/96c91d5c-e9e4-5815-8ae1-11d957e86170
-- title:
--   P2 M period ring base base fixed  60a7ba633e9a: P2 M period ring base base fixed  60a7ba633e9a
-- statement:
--   The P2 M period ring base base fixed  60a7ba633e9a construction uses the P2 M period ring base base fixed  60a7ba633e9a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/FixedBaseSurjectivity/BaseFixed.lean#L82-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/FixedBaseSurjectivity/BaseFixed.lean#L82-L112

import Definitions.hex_44.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_GaloisPeriodCyclotomic
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_54.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_ThetaAlgebraMap_ThAlgebraMap
import Definitions.hex_47.hex_cf.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_BaseFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
open BaseA

theorem P2M_period_ring_base_base_fixed__60a7ba633e9a (l : ℕ) [Fact l.Prime] : ∀ L : Fld l, FiniteDimensional ℚ_[l] L →
    ∃ (f : ℕ) (b : Fin f → B l),
    (∀ i, b i ∈ Ainf' l ∧ ∀ σ ∈ L.fixingSubgroup, σB σ (b i) = b i) ∧
    ∀ x, (∀ σ ∈ L.fixingSubgroup, σB σ x = x) → ∃ q : Fin f → ℚ_[l], x = ∑ i, qB l (q i) * b i := by sorry

alias «period_ring_base».«base_fixed'» := P2M_period_ring_base_base_fixed__60a7ba633e9a

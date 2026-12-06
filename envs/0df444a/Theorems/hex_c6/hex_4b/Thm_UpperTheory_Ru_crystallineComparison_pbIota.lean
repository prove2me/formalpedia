-- Prove2me | Theorems.hex_c6.hex_4b.Thm_UpperTheory_Ru_crystallineComparison_pbIota
-- name    : UpperTheory.Ru.crystallineComparison.pbIota
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:39:17.836746+00:00
-- url     : https://prove2.me/theorems/c64b9fbc-b592-5a1f-be4f-a0aab3c771e3
-- title:
--   crystalline Comparison: pb Iota
-- statement:
--   The crystalline Comparison construction uses the pb Iota property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/GalAwayCongr.lean#L113-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/GalAwayCongr.lean#L113-L123

import Definitions.hex_55.hex_4c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_AbsInvOf
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_cc.hex_01.Def_GroundTheory_PAdicHodge_ACrisBdRInj
import Definitions.hex_54.hex_42.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GalAwayCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison UpperTheory.Ru.crystallineComparison
open UpperTheory.Ru.crystallineComparison.PBIota

theorem UpperTheory.Ru.crystallineComparison.pbIota :
    ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) (B₀ : PB l K), ∃ ι : B₀.C →+* (per l K).B, Function.Injective ι ∧ (∀ a, ι (B₀.c a) = (per l K).i a) ∧ (∀ z, ι (algebraMap ℚ_[l] B₀.C z) = (per l K).q z) ∧ ∀ g x, ι (B₀.σ g x) = (per l K).σ g (ι x) := by sorry

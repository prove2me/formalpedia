-- Prove2me | Theorems.hex_cf.hex_b8.Thm_P2M_GlobalTheory_ParIndExact_not_isSubquotient_ind__14da5dfb6c87
-- name    : P2M_GlobalTheory_ParIndExact_not_isSubquotient_ind__14da5dfb6c87
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:09:52.075057+00:00
-- url     : https://prove2.me/theorems/cfb884ae-57d3-57b0-b3ea-f0598f6fda4a
-- title:
--   P2 M Global Theory Par Ind Exact not is Subquotient ind  14da5dfb6c87: P2 M Global Theory Par Ind Exact not is Subquotient ind  14da5dfb6c87
-- statement:
--   The P2 M Global Theory Par Ind Exact not is Subquotient ind  14da5dfb6c87 construction uses the P2 M Global Theory Par Ind Exact not is Subquotient ind  14da5dfb6c87 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleSubquotientTwoBlockConstituents.lean#L278-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleSubquotientTwoBlockConstituents.lean#L278-L290

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel
open GlobalTheory GlobalTheory.ParIndExact
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {n : Type} [Fintype n] [DecidableEq n] {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem P2M_GlobalTheory_ParIndExact_not_isSubquotient_ind__14da5dfb6c87 (e : a ⊕ b ≃ n) {V U : Type} [AddCommGroup V] [Module ℂ V] [Subsingleton V]
    [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ (GL a k × GL b k) V)
    {π : Representation ℂ (GL n k) U} (hπ : π.IsIrreducible) : ¬ IsSubquotient π (ind₂ e ρ) := by sorry

alias «GlobalTheory».«ParIndExact».«not_isSubquotient_ind₂» := P2M_GlobalTheory_ParIndExact_not_isSubquotient_ind__14da5dfb6c87

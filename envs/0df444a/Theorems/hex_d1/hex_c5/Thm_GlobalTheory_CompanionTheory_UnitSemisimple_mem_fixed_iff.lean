-- Prove2me | Theorems.hex_d1.hex_c5.Thm_GlobalTheory_CompanionTheory_UnitSemisimple_mem_fixed_iff
-- name    : GlobalTheory.CompanionTheory.UnitSemisimple.mem_fixed_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:23:29.03314+00:00
-- url     : https://prove2.me/theorems/d1c5a279-6c0c-5b96-92c4-9c1018082a12
-- title:
--   Unit Semisimple: mem fixed iff
-- statement:
--   The Unit Semisimple construction uses the mem fixed iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdmissibleUnitarySemisimple.lean#L57-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdmissibleUnitarySemisimple.lean#L57-L63

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_64.hex_ec.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_OrbitFinite
import Definitions.hex_76.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleUnitarySemisimple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitSemisimple
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.UnitSemisimple.mem_fixed_iff {G : Type} [Group G] (ρ : Representation ℂ G V) (K : Subgroup G) (v : V) :
    v ∈ fixed ρ K ↔ ∀ k ∈ K, ρ k v = v := by sorry

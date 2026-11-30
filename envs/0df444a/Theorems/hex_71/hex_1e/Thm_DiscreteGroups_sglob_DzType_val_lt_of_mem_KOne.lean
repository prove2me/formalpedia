-- Prove2me | Theorems.hex_71.hex_1e.Thm_DiscreteGroups_sglob_DzType_val_lt_of_mem_KOne
-- name    : DiscreteGroups.sglob.DzType.val_lt_of_mem_KOne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:31:11.80993+00:00
-- url     : https://prove2.me/theorems/711eceed-9eb1-4e45-a5eb-8a2fb333983f
-- title:
--   Dz Type: val lt of mem KOne
-- statement:
--   The Dz Type construction uses the val lt of mem KOne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenMat.lean#L108-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenMat.lean#L108-L111

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_01.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsGenericDetRepTwo_461173a5118a9903
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_3e.hex_e7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}

theorem DiscreteGroups.sglob.DzType.val_lt_of_mem_KOne {u : GL (Fin m) k} (hu : u ∈ KOne k (Fin m)) {i j : Fin m} (hij : i ≠ j) :
    valuation k ((u : Matrix (Fin m) (Fin m) k) i j) < 1 := by sorry

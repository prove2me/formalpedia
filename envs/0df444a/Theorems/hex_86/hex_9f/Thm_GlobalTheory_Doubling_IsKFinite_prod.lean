-- Prove2me | Theorems.hex_86.hex_9f.Thm_GlobalTheory_Doubling_IsKFinite_prod
-- name    : GlobalTheory.Doubling.IsKFinite.prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:17:50.566425+00:00
-- url     : https://prove2.me/theorems/869f4ef5-a975-54f3-86d0-f8f6fef76d8e
-- title:
--   Is KFinite: prod
-- statement:
--   The Is KFinite construction uses the prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitFinCutIdeleOfNotMem.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitFinCutIdeleOfNotMem.lean#L23-L30

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_e8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialOfLocal
import Definitions.hex_7d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitFinCutIdeleOfNotMem
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_cb.hex_63.Thm_GlobalTheory_LocalGlobalChar_ev_ind
import Theorems.hex_e5.hex_9f.Thm_GlobalTheory_LocalGlobalChar_tendsto_eps_tens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU Filter Topology
open GlobalTheory.LocalGlobalChar (eps ev_ind tendsto_eps_tens)
variable {G : Type} [Group G] {K : Subgroup G}

theorem GlobalTheory.Doubling.IsKFinite.prod {ι : Type} (S : Finset ι) {Φ : ι → G → ℂ} (h : ∀ i ∈ S, IsKFinite K (Φ i)) :
    IsKFinite K fun g => ∏ i ∈ S, Φ i g := by sorry

-- Prove2me | Theorems.hex_92.hex_a1.Thm_GlobalTheory_T_isCompact_annihilator_openSubgroup_finiteAdeles
-- name    : GlobalTheory.T.isCompact_annihilator_openSubgroup_finiteAdeles
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T01:09:21.330791+00:00
-- url     : https://prove2.me/theorems/92a1b62c-d1b1-5275-bc88-948fc4a0f57f
-- title:
--   T: is Compact annihilator open Subgroup finite Adeles
-- statement:
--   The T construction uses the is Compact annihilator open Subgroup finite Adeles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactAnnihilatorOpenSubgroupFiniteAdelesStatement.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactAnnihilatorOpenSubgroupFiniteAdelesStatement.lean#L12-L16

import Mathlib
import Definitions.hex_97.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAnnihilatorOpenSubgroupFiniteAdeles
import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_fc.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumCMPreservesSchwartzHeisenberStatement
import Definitions.hex_6f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAnnihilatorOpenSubgroupFiniteAdelesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isCompact_annihilator_openSubgroup_finiteAdeles : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsStd ψ →
    ∀ (κ : Type) [Fintype κ] (L : AddSubgroup (κ → FiniteAdeleRing (𝓞 F) F)),
      IsOpen (L : Set (κ → FiniteAdeleRing (𝓞 F) F)) →
      IsCompact {x : κ → FiniteAdeleRing (𝓞 F) F | ∀ y ∈ L, ψ (pairA F 0 (x ⬝ᵥ y)) = 1} := by sorry

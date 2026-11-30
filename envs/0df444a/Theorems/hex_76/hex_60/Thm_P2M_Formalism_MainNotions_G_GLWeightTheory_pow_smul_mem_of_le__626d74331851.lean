-- Prove2me | Theorems.hex_76.hex_60.Thm_P2M_Formalism_MainNotions_G_GLWeightTheory_pow_smul_mem_of_le__626d74331851
-- name    : P2M_Formalism_MainNotions_G_GLWeightTheory_pow_smul_mem_of_le__626d74331851
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:58:35.445206+00:00
-- url     : https://prove2.me/theorems/7660c587-0caf-5af0-afe2-4689a92ae4eb
-- title:
--   P2 M Formalism Main Notions G GLWeight Theory pow smul mem of le  626d74331851: P2 M Formalism Main Notions G GLWeight Theory pow smul mem of le  626d74331851
-- statement:
--   The P2 M Formalism Main Notions G GLWeight Theory pow smul mem of le  626d74331851 construction uses the P2 M Formalism Main Notions G GLWeight Theory pow smul mem of le  626d74331851 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CyclicSubmoduleIsSubrepresentation.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CyclicSubmoduleIsSubrepresentation.lean#L53-L57

import Definitions.hex_68.hex_91.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_OperatorsKillInvariantProjection
import Definitions.hex_4f.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CyclicSubmoduleIsSubrepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem P2M_Formalism_MainNotions_G_GLWeightTheory_pow_smul_mem_of_le__626d74331851 {O W : Type} [CommRing O] [AddCommGroup W] [Module O W] (M : Submodule O W) (c : O) {a b : ℕ}
    (hab : a ≤ b) {z : W} (h : c ^ a • z ∈ M) : c ^ b • z ∈ M := by sorry

alias «Formalism».«MainNotions».«G».«GLWeightTheory».«pow_smul_mem_of_le'» := P2M_Formalism_MainNotions_G_GLWeightTheory_pow_smul_mem_of_le__626d74331851

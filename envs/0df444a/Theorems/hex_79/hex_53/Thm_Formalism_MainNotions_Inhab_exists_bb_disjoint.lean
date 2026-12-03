-- Prove2me | Theorems.hex_79.hex_53.Thm_Formalism_MainNotions_Inhab_exists_bb_disjoint
-- name    : Formalism.MainNotions.Inhab.exists_bb_disjoint
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T06:59:57.105153+00:00
-- url     : https://prove2.me/theorems/79536880-9e44-52a3-bbea-5b7097e30922
-- title:
--   Inhab: exists bb disjoint
-- statement:
--   The Inhab construction uses the exists bb disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/HostFam.lean#L165-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/HostFam.lean#L165-L202

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField
open scoped Pointwise

theorem Formalism.MainNotions.Inhab.exists_bb_disjoint (m g0 : ℕ) (hm : m ≠ 0) (hg0 : g0.Prime) : ∃ g1 : ℕ, g0 < g1 ∧ g1.Prime ∧
    g1 ≡ 1 [MOD m] ∧ Disjoint (Formalism.CyclotomicNorms.BB 9 g0) (Formalism.CyclotomicNorms.BB 9 g1) := by sorry

-- Prove2me | Theorems.hex_b8.hex_e0.Thm_UpperTheory_isCommensurated_iwahoriSubgroup_gl_fin
-- name    : UpperTheory.isCommensurated_iwahoriSubgroup_gl_fin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T03:25:16.134377+00:00
-- url     : https://prove2.me/theorems/b8e0c6b6-7650-53e2-a979-7d34afbf7448
-- title:
--   Upper Theory: is Commensurated iwahori Subgroup gl fin
-- statement:
--   The Upper Theory construction uses the is Commensurated iwahori Subgroup gl fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IwahoriCommensurability/IsCommensuratedIwahoriSubgroupGlFin.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IwahoriCommensurability/IsCommensuratedIwahoriSubgroupGlFin.lean#L10-L14

import Mathlib
import Definitions.hex_3a.hex_cc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_AuxiliaryPrimeFunction
import Definitions.hex_ed.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriDoubleCosetTorusNilpotent
import Definitions.hex_c6.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddCharConductorMaxIdeal
import Definitions.hex_ac.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeedOrbKVanish
import Definitions.hex_f3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IwahoriSubgroupDefinitionsAgree
import Definitions.hex_c0.hex_ef.Def_Development_AutomorphicArithmetic_IwahoriCommensurability_IsCommensuratedIwahoriGl
import Definitions.hex_97.hex_d8.Def_Development_AutomorphicArithmetic_IwahoriCommensurability_IsCommensuratedIwahoriSubgroupGlFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG

theorem UpperTheory.isCommensurated_iwahoriSubgroup_gl_fin :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ), Formalism.UG.IsCommensurated (GlobalTheory.SmGL.iwahori k (Fin n)) := by sorry

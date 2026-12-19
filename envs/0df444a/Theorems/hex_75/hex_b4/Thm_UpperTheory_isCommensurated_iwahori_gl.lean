-- Prove2me | Theorems.hex_75.hex_b4.Thm_UpperTheory_isCommensurated_iwahori_gl
-- name    : UpperTheory.isCommensurated_iwahori_gl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T03:20:16.915826+00:00
-- url     : https://prove2.me/theorems/75b448f5-1a46-53f5-bc45-93c2b46dfffe
-- title:
--   Upper Theory: is Commensurated iwahori gl
-- statement:
--   The Upper Theory construction uses the is Commensurated iwahori gl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IwahoriCommensurability/IsCommensuratedIwahoriGl.lean#L7-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IwahoriCommensurability/IsCommensuratedIwahoriGl.lean#L7-L31

import Mathlib
import Definitions.hex_3a.hex_cc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_AuxiliaryPrimeFunction
import Definitions.hex_14.hex_6f.Def_GroundTheory_AutomorphicForms_AffineBruhat
import Definitions.hex_f3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IwahoriSubgroupDefinitionsAgree
import Definitions.hex_c0.hex_ef.Def_Development_AutomorphicArithmetic_IwahoriCommensurability_IsCommensuratedIwahoriGl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal Matrix

theorem UpperTheory.isCommensurated_iwahori_gl :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ), IsCommensurated (iwahori k n) := by sorry

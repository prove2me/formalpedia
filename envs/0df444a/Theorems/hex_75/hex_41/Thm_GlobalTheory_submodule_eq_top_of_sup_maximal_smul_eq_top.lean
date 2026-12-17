-- Prove2me | Theorems.hex_75.hex_41.Thm_GlobalTheory_submodule_eq_top_of_sup_maximal_smul_eq_top
-- name    : GlobalTheory.submodule_eq_top_of_sup_maximal_smul_eq_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:44:53.354966+00:00
-- url     : https://prove2.me/theorems/7541dfc5-0844-5a2d-91d6-081e2b45d16c
-- title:
--   Global Theory: submodule eq top of sup maximal smul eq top
-- statement:
--   The Global Theory construction uses the submodule eq top of sup maximal smul eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubmoduleEqTopOfSupMaximalSmulEqTop.lean#L9-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubmoduleEqTopOfSupMaximalSmulEqTop.lean#L9-L37

import Mathlib
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechGluingOfKodairaSpencerRelation
import Definitions.hex_f8.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubmoduleEqTopOfSupMaximalSmulEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LogKS Formalism.L2.Pj
open GlobalTheory

theorem GlobalTheory.submodule_eq_top_of_sup_maximal_smul_eq_top :
    ∀ (R : Type) [CommRing R] (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N]
      (M : Submodule R N), (∀ m : Ideal R, m.IsMaximal → M ⊔ m • ⊤ = ⊤) → M = ⊤ := by sorry

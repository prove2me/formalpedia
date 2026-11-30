-- Prove2me | Theorems.hex_50.hex_fe.Thm_GlobalTheory_WeilDeligne_exists_proj_of_iSupIndep
-- name    : GlobalTheory.WeilDeligne.exists_proj_of_iSupIndep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:55:36.605248+00:00
-- url     : https://prove2.me/theorems/50fec6b8-34e3-57c7-bb5a-33ef9a4a8b53
-- title:
--   Weil Deligne: exists proj of i Sup Indep
-- statement:
--   The Weil Deligne construction uses the exists proj of i Sup Indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPurePairIffMonodromyFiltration.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPurePairIffMonodromyFiltration.lean#L13-L24

import Mathlib
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_51.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPurePairIffMonodromyFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.WeilDeligne
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {U : ℤ → Submodule K V}
  {N : End K V}

theorem GlobalTheory.WeilDeligne.exists_proj_of_iSupIndep (hi : iSupIndep U) (ht : ⨆ i, U i = ⊤) :
    ∃ p : ℤ → End K V, (∀ d v, p d v ∈ U d) ∧ (∀ d, ∀ v ∈ U d, p d v = v) ∧
      (∀ d e, e ≠ d → ∀ v ∈ U e, p d v = 0) ∧
      ∀ (S : Submodule K V) (v : V), (∀ d, p d v ∈ S) → v ∈ S := by sorry

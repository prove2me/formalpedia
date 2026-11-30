-- Prove2me | Theorems.hex_59.hex_57.Thm_GlobalTheory_T_exists_H2_preimage_of_monotone_open_exhaustion
-- name    : GlobalTheory.T.exists_H2_preimage_of_monotone_open_exhaustion
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:16:55.763732+00:00
-- url     : https://prove2.me/theorems/59574f45-475e-426d-b124-9e0c288e4948
-- title:
--   T: exists H2 preimage of monotone open exhaustion
-- statement:
--   The T construction uses the exists H2 preimage of monotone open exhaustion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/H2TwistFromOpenUnionStatement.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/H2TwistFromOpenUnionStatement.lean#L8-L13

import Mathlib
import Definitions.hex_23.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H2TwistFromOpenUnion
import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_ba.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H2TwistFromOpenUnionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2
open Formalism.NG (KO)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_H2_preimage_of_monotone_open_exhaustion : ∀ {O : Type} [CommRing O] [TopologicalSpace O] {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    (ε : G →* Oˣ) {M : Type} [AddCommGroup M] [Module O M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousSMul O M] (N : ℕ → Submodule O M), Monotone N → (∀ n, IsOpen (N n : Set M)) → (∀ x, ∃ n, x ∈ N n) →
    ∀ z : H2 (twist ε M), ∃ n, ∃ z' : H2 (twist ε (N n)),
      mapH2 (twist ε (N n)) (twist ε M) (N n).subtype continuous_subtype_val (twist_map ε (N n).subtype) z' = z := by sorry

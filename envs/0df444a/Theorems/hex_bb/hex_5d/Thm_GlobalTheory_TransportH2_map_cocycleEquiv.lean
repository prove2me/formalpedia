-- Prove2me | Theorems.hex_bb.hex_5d.Thm_GlobalTheory_TransportH2_map_cocycleEquiv
-- name    : GlobalTheory.TransportH2.map_cocycleEquiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:12:35.786704+00:00
-- url     : https://prove2.me/theorems/bb5dce7e-b34a-521d-87ef-883131a51740
-- title:
--   Transport H2: map cocycle Equiv
-- statement:
--   The Transport H2 construction uses the map cocycle Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NatCardH2CompEquiv.lean#L39-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NatCardH2CompEquiv.lean#L39-L64

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_22.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfRetract
import Definitions.hex_89.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCardH2CompEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2 GlobalTheory.FunctorialityH2
open GlobalTheory GlobalTheory.TransportH2
variable {R : Type} [CommRing R] {G Γ : Type} [Group G] [TopologicalSpace G] [Group Γ]
  [TopologicalSpace Γ] {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul R M]

theorem GlobalTheory.TransportH2.map_cocycleEquiv (i : G ≃ₜ* Γ) (rho : Representation R Γ M) :
    ((B2 rho).comap (Z2 rho).subtype).map (cocycleEquiv i rho : Z2 rho →ₗ[R] _) =
      (B2 (rho.comp i.toMulEquiv.toMonoidHom)).comap
        (Z2 (rho.comp i.toMulEquiv.toMonoidHom)).subtype := by sorry

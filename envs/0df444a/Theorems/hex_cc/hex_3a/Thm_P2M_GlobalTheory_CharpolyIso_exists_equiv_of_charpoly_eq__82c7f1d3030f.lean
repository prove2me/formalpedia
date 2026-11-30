-- Prove2me | Theorems.hex_cc.hex_3a.Thm_P2M_GlobalTheory_CharpolyIso_exists_equiv_of_charpoly_eq__82c7f1d3030f
-- name    : P2M_GlobalTheory_CharpolyIso_exists_equiv_of_charpoly_eq__82c7f1d3030f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:25:40.207997+00:00
-- url     : https://prove2.me/theorems/cc3aab40-4a4d-4f4d-b430-3a42c8046cb5
-- title:
--   P2 M Global Theory Charpoly Iso exists equiv of charpoly eq  82c7f1d3030f: P2 M Global Theory Charpoly Iso exists equiv of charpoly eq  82c7f1d3030f
-- statement:
--   The P2 M Global Theory Charpoly Iso exists equiv of charpoly eq  82c7f1d3030f construction uses the P2 M Global Theory Charpoly Iso exists equiv of charpoly eq  82c7f1d3030f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BrauerNesbittExistsEquivOfCharpolyEqHypotheses.lean#L165-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BrauerNesbittExistsEquivOfCharpolyEqHypotheses.lean#L165-L171

import Mathlib
import Definitions.hex_e6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyLinearEquivOfCharpolyEq
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittExistsEquivOfCharpolyEqHypotheses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CharpolyIso
open Module Polynomial GlobalTheory.TraceIso
variable {k A : Type} [Field k] [Ring A] [Algebra k A]

theorem P2M_GlobalTheory_CharpolyIso_exists_equiv_of_charpoly_eq__82c7f1d3030f : ∀ {k Γ V W : Type} [Field k] [Monoid Γ] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [FiniteDimensional k V] [FiniteDimensional k W] (ρ : Representation k Γ V)
    (σ : Representation k Γ W), ρ.IsSemisimpleRepresentation → σ.IsSemisimpleRepresentation →
    (∀ a : MonoidAlgebra k Γ, LinearMap.charpoly (ρ.asAlgebraHom a) =
      LinearMap.charpoly (σ.asAlgebraHom a)) →
    ∃ e : V ≃ₗ[k] W, ∀ g v, e (ρ g v) = σ g (e v) := by sorry

alias «GlobalTheory».«CharpolyIso».«exists_equiv_of_charpoly_eq'» := P2M_GlobalTheory_CharpolyIso_exists_equiv_of_charpoly_eq__82c7f1d3030f

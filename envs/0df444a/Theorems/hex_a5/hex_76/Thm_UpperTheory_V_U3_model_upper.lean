-- Prove2me | Theorems.hex_a5.hex_76.Thm_UpperTheory_V_U3_model_upper
-- name    : UpperTheory.V.U3.model_upper
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:47:15.507941+00:00
-- url     : https://prove2.me/theorems/a5761481-0d9f-5219-a9ef-e7b3d7223cfd
-- title:
--   U3: model upper
-- statement:
--   The U3 construction uses the model upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ModelUpper.lean#L103-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ModelUpper.lean#L103-L250

import Definitions.hex_50.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ModelSigns
import Definitions.hex_ed.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_GradedModelSpansCotOfRigidWeights
import Definitions.hex_83.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ModelIdealFinitenessOfWeightZeroFinite
import Definitions.hex_c2.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_GradedModelPointConditionOfPtHyp
import Definitions.hex_56.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_GradedModelDerivationConditionOfPtHyp
import Definitions.hex_95.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ConjTor
import Definitions.hex_38.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_NormO
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_89.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ModelUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.HV
set_option maxHeartbeats 1000000

theorem UpperTheory.V.U3.model_upper :
    ∀ {l : ℕ} [Fact l.Prime] {c : Coef l} {Γ H : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      {η : Γ →* ℤˣ} {Ψ : Γ →* (c.O)ˣ} {N : Set Γ} {ι : H →* Γ} {hι : Continuous ι}
      {U : Univ (GCond.noCondition c.O (η.comp ι) (Ψ.comp ι))} {I : Ideal U.R} {cc g₁ : Γ} (S : SRing N hι U I cc g₁) (M : Model S (PadicAlgCl l)), l ≠ 2 → Marks η Ψ cc g₁ →
      LemmaM → Module.Finite c.O (weightZeroSubalgebra c.O S.r.hom) → PtHyp η S.r.hom M.x₀ → ∀ σ : Γ, η σ = 1 →
      (∀ f : S.R →ₐ[c.O] PadicAlgCl l, TwoPt η S.r.hom f → trDiff η Ψ S.r.hom σ f ≠ 0) →
      M.len ≠ ⊤ ∧ ∃ T : Finset (S.R →ₐ[c.O] PadicAlgCl l), CoversPt η S.r.hom T ∧
        (∀ f ∈ T, ∀ f' ∈ T, ∀ t : (PadicAlgCl l)ˣ, push f' S.r.hom = conjBy (tor _ t) (push f S.r.hom) → f = f') ∧
        UpperTheory.V.Chr.nrm l c.O M.len ≤ 2 * ∑ f ∈ T, vl l (trDiff η Ψ S.r.hom σ f) := by sorry

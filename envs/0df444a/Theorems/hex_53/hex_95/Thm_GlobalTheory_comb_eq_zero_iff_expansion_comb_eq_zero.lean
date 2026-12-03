-- Prove2me | Theorems.hex_53.hex_95.Thm_GlobalTheory_comb_eq_zero_iff_expansion_comb_eq_zero
-- name    : GlobalTheory.comb_eq_zero_iff_expansion_comb_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:11:33.115993+00:00
-- url     : https://prove2.me/theorems/5395d93a-4bc8-5a8e-98f9-bdc9d4533f20
-- title:
--   Global Theory: comb eq zero iff expansion comb eq zero
-- statement:
--   The Global Theory construction uses the comb eq zero iff expansion comb eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/CombEqZeroIffExpansionCombEqZero.lean#L18-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/CombEqZeroIffExpansionCombEqZero.lean#L18-L39

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_7c.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_WeightIndep
import Definitions.hex_41.hex_53.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtIffStalks
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_bd.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_VanishOfTermsVanish
import Definitions.hex_a4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsFSum
import Definitions.hex_1b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CombEqZeroIffExpansionCombEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory

theorem GlobalTheory.comb_eq_zero_iff_expansion_comb_eq_zero : ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R), AdmBase R I → ∀ (D : DegData R I) (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G) (k : ℕ) (n : ℕ) (c : Fin n → R) (σ : Fin n → LB.Sec (LB.LinComb U.LG.L (K := Fin 1) (fun _ => 𝟙 G.left) (fun _ => (k : ℤ)))) (f : Fin n → ∀ α, D.toPre.SecB k α), (∀ i e, U.ExpandsAt e k (σ i) (f i)) → ((∀ j, ∑ i, resTop _ (scal G.hom (c i)) * (σ i).f j = 0) → ∀ α j, ∑ i, resTop _ (scal D.toPre.P.A.hom (c i)) * (f i α).f j = 0) ∧ (GeometricallyConnected G.hom → (∀ α j, ∑ i, resTop _ (scal D.toPre.P.A.hom (c i)) * (f i α).f j = 0) → ∀ j, ∑ i, resTop _ (scal G.hom (c i)) * (σ i).f j = 0) := by sorry

-- Prove2me | Theorems.hex_be.hex_0c.Thm_GlobalTheory_FewZeros_card_lt_fibre
-- name    : GlobalTheory.FewZeros.card_lt_fibre
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:45:43.142342+00:00
-- url     : https://prove2.me/theorems/be0ccedc-edfc-53c7-a5ac-233464416aad
-- title:
--   Few Zeros: card lt fibre
-- statement:
--   The Few Zeros construction uses the card lt fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/CardTorsionTranslateZerosLt.lean#L216-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/CardTorsionTranslateZerosLt.lean#L216-L258

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_ca.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemiAbelianTorsionFiniteAndClosedPointFiniteOrde
import Definitions.hex_f7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowEqTorus
import Definitions.hex_31.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionZerosTwistLe
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusProdSec
import Definitions.hex_0c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ProdSurjectiveGeometricPoints
import Definitions.hex_35.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueOfIsAdicComplete
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_bb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionTranslateZerosLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.FewZeros

theorem GlobalTheory.FewZeros.card_lt_fibre (h : Out.Laws) (h₂ : Out.Laws2) {S : Scheme.{0}} (P : Out.PolAV S) {K : Type} [Field K]
    [IsAlgClosed K] (r : Sp K ⟶ S) (θ : P.L.Sec) (hθ : ∃ x ∈ Out.nonzeroLocus θ, P.A.hom x ∈ Set.range r)
    {N n g m : ℕ} (hg : P.g ≤ g) (hN : 4 ≤ N) (hn : (n : K) ≠ 0) (hb : m * (N ^ g * g.factorial) < n ^ 2)
    (c : Over.mk r ⟶ P.A) :
    m * Nat.card {b : Over.mk r ⟶ P.A // b ^ n = 1 ∧ ¬ ⊤ ≤ (c * b).left ⁻¹ᵁ Out.nonzeroLocus θ} <
      Nat.card {b : Over.mk r ⟶ P.A // b ^ n = 1} := by sorry

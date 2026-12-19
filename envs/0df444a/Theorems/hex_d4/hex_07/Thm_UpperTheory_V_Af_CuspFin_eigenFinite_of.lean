-- Prove2me | Theorems.hex_d4.hex_07.Thm_UpperTheory_V_Af_CuspFin_eigenFinite_of
-- name    : UpperTheory.V.Af.CuspFin.eigenFinite_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:20:58.799553+00:00
-- url     : https://prove2.me/theorems/d407b3ee-ced3-59fa-8d8d-dcca14e06ff3
-- title:
--   Cusp Fin: eigen Finite of
-- statement:
--   The Cusp Fin construction uses the eigen Finite of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CuspidalFiniteness/ExistsZalgOfCenterU.lean#L126-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CuspidalFiniteness/ExistsZalgOfCenterU.lean#L126-L167

import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_eb.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsArchSmoothOfContDiffChart
import Definitions.hex_4b.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConstantTermEqZeroOfIsCuspidal
import Definitions.hex_bf.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsKFiniteTotallyRealModelOfIsKFinite
import Definitions.hex_44.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ModerateGrowthTotallyRealModelOfModerateGrowth
import Definitions.hex_4a.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MapCenterEnvelopingProductGLMemCapelliAlgebra
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite
import Definitions.hex_f9.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_ExistsZalgOfCenterU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep UpperTheory.V GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.CuspFin
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {a : ℕ}

theorem UpperTheory.V.Af.CuspFin.eigenFinite_of (hc : ∀ φ : TR.Sm F a, TR.IsCuspForm φ → φ.1 ∈ cuspForms F a) (ι : Type) [Fintype ι]
    (b : Module.Basis ι ℝ (TR.Lie F a)) (P : Polynomial ℂ) (hP : P.Monic) (hd : 0 < P.natDegree) (c : ℂ)
    (L : Subgroup (GL (Fin a) (Af F))) (hL : IsOpen (L : Set (GL (Fin a) (Af F)))) :
    FiniteDimensional ℂ (Submodule.span ℂ {φ : TR.Sm F a | TR.IsCuspForm φ ∧ (∀ k ∈ L, TR.finRep F a k φ = φ) ∧
      Polynomial.aeval (∑ l, TR.lie F a (b l) * TR.lie F a (b l)) P φ = 0 ∧ TR.lie F a (TR.oneL F a) φ = c • φ}) := by sorry

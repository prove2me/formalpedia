-- Prove2me | Theorems.hex_8b.hex_b1.Thm_PositivityTheory_Xgn_TestGroupPoint_chart_matrices
-- name    : PositivityTheory.Xgn.TestGroupPoint.chart_matrices
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:30:57.240988+00:00
-- url     : https://prove2.me/theorems/8bb1e560-5317-52f5-a588-5483fa27ab83
-- title:
--   Test Group Point: chart matrices
-- statement:
--   The Test Group Point construction uses the chart matrices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ChartMatrices.lean#L149-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ChartMatrices.lean#L149-L207

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_5e.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsFractionRingOfIntegers
import Definitions.hex_74.hex_4c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FreeOfFg
import Definitions.hex_1f.hex_b8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdChart
import Definitions.hex_95.hex_d5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ChartMatrices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint

theorem PositivityTheory.Xgn.TestGroupPoint.chart_matrices {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    {E : Type} [Field E] [NumberField E] {c : E ≃+* E} {p R N : ℕ} (hR : 1 ≤ R)
    {Ω : Type} [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω] (D : HTChart A K c p R N Ω)
    {C O : Type} [Field C] [CommRing O] [Algebra O C] [Algebra A O] {κ : O}
    {V Ω' : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
    [AddCommGroup Ω'] [Module C Ω'] [Module O Ω'] [IsScalarTower O C Ω']
    {v : Valuation C NNReal} (hv : v.Integers O) (P : HTPoint C O c κ N V Ω')
    (ι₀ : D.om →ₛₗ[algebraMap A O] Ω') (hr : D.ReducesTo (algebraMap A O) P ι₀) :
    ∃ (g : ℕ) (io : D.om →ₛₗ[algebraMap A O] (Fin g → O)) (Hm : Matrix (Fin g) (Ix E N) O)
      (Eg : Matrix (Ix E N) (Ix E N) O),
      Submodule.span O (Set.range io) = ⊤ ∧
      (∀ f : D.om →ₛₗ[algebraMap A O] C, ∃ ev : (Fin g → C) →ₗ[C] C,
        ∀ u, ev (fun k => algebraMap O C (io u k)) = f u) ∧
      Fintype.card (Ix E N) = g + g ∧ Egᵀ = -Eg ∧
      (∃ Ei : Matrix (Ix E N) (Ix E N) O, Ei * Eg = 1 ∧ Hm * Ei * Hmᵀ = 0) ∧
      (∀ m m', Eg m m' - ((D.e (dl m) (dl m')).val : O) ∈ Ideal.span {(p : O)}) ∧
      ∀ m k, Hm k m - io ⟨D.h (dl m), D.h_mem _⟩ k ∈ Ideal.span {(p : O)} := by sorry

-- Prove2me | Theorems.hex_b1.hex_92.Thm_GlobalTheory_ZH_ThetaData_exists_iso
-- name    : GlobalTheory.ZH.ThetaData.exists_iso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:18:16.05744+00:00
-- url     : https://prove2.me/theorems/b19251d5-f086-517b-9702-045f0ebfd36e
-- title:
--   Theta Data: exists iso
-- statement:
--   The Theta Data construction uses the exists iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsTwistSections.lean#L125-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsTwistSections.lean#L125-L163

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_ca.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByOfSpans
import Definitions.hex_9b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsChartUnit
import Definitions.hex_8e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaPullbackNonzeroOnClosedFibreStatement
import Definitions.hex_00.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTwistSections
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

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
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.ThetaData
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]

theorem GlobalTheory.ZH.ThetaData.exists_iso [ArithBase o Ω] (hLL : GlobalTheory.UT.LL) {S : ThetaSys o Ω} (ρ : S.Real) {B : Scheme.{0}} (A' : Over B)
    [GrpObj A'] [IsCommMonObj A'] [IsIntegral A'.left] {f : B ⟶ Sp S.R} {F : A'.left ⟶ ρ.P.A.left}
    (h : IsGrpPullback A' ρ.P.A f F) {Y : Scheme.{0}} (a : A'.left ⟶ Y) {O : LB Y} (hO : O.IsLB) (st : S.J → O.Sec)
    (hc : ∀ (K : Type) [Field K] (x : Sp K ⟶ A'.left) (v : S.J → K), ρ.Crd (x ≫ F) v → Crd O st (x ≫ a) v) :
    ∃ (θ : (ρ.P.L.pull F).Sec) (w : LB.Iso ((ρ.P.L.pull F).pull (mulN A' (ρ.n ^ ρ.k)).left) (O.pull a)), w.IsGen ∧
      ∀ (x : A'.left) (i : O.ι) (j : (ρ.P.L.pull F).ι), a x ∈ O.U i →
        (mulN A' (ρ.n ^ ρ.k)).left x ∈ (ρ.P.L.pull F).U j →
        gs a x _ ((st ρ.i₀).f i) = gs (𝟙 _) x _ (w.s (fun _ => i, fun _ => j)).val *
          gs (mulN A' (ρ.n ^ ρ.k)).left x _ (θ.f j) := by sorry

-- Prove2me | Theorems.hex_79.hex_d8.Thm_GlobalTheory_ArcInputCompare_exists_level_of_arcIn
-- name    : GlobalTheory.ArcInputCompare.exists_level_of_arcIn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:55:59.589508+00:00
-- url     : https://prove2.me/theorems/79d85b8b-c6e8-513c-bfe5-c6549878e9f6
-- title:
--   Arc Input Compare: exists level of arc In
-- statement:
--   The Arc Input Compare construction uses the exists level of arc In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/InjectiveOfIsAlgebraic.lean#L425-L447
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/InjectiveOfIsAlgebraic.lean#L425-L447

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_a9.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_TateUniformizationInput
import Definitions.hex_e8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PsiGenOnInteriorOfPsiUnitOn
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_cf.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_WeilQkPairingExistsUniqueTorus
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_67.hex_96.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_MemOfPowEqInt
import Definitions.hex_d6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InjectiveOfIsAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj NumberField
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ArcInputCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {O' : Type} [CommRing O'] [IsDomain O'] {b : O →+* O'}

theorem GlobalTheory.ArcInputCompare.exists_level_of_arcIn (a : ArcIn D l β O' b) (gam : c.F →+* FractionRing O')
    (hg : ∀ x, gam (β x) = algebraMap O' (FractionRing O') (b x)) (r z : O) (hr : ((β r : c.F) : ℂ) = H.rt0)
    (hz : ((β z : c.F) : ℂ) = zeta l.A) :
    TateUniformizationInput.GtDetCond D a.oa (AlgebraicClosure (FractionRing O'))
      (algebraMap (FractionRing O') _ (gam (TateUniformizationInput.coeffRt c))) ∧
    ∃ lv : TateUniformizationInput.QLevel D l a.oa (FractionRing O'), lv.etaA = a.etaA ∧ (∀ v ∈ halfLat D l, lv.eta v = a.eta v) ∧
      ∃ J : TateUniformizationInput.QTateIso D a.oa (AlgebraicClosure (FractionRing O')),
        J.Induces lv (Algebra.ofId (FractionRing O') _) (algebraMap (FractionRing O') _ (gam (TateUniformizationInput.coeffZeta c))) := by sorry

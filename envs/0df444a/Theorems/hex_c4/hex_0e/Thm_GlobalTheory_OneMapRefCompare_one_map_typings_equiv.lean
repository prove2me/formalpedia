-- Prove2me | Theorems.hex_c4.hex_0e.Thm_GlobalTheory_OneMapRefCompare_one_map_typings_equiv
-- name    : GlobalTheory.OneMapRefCompare.one_map_typings_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:23:44.737343+00:00
-- url     : https://prove2.me/theorems/c40e1f31-353e-5c38-9b91-16cac91ef0b6
-- title:
--   One Map Ref Compare: one map typings equiv
-- statement:
--   The One Map Ref Compare construction uses the one map typings equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneMapTypingsEquiv.lean#L534-L571
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneMapTypingsEquiv.lean#L534-L571

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_81.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_RationalLaws_RationalAdjointLaw
import Definitions.hex_d4.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConstOfConstOnDictLat
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
import Definitions.hex_87.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGroupActsByLiftTranslationPrincipalType
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstRelIffTwistFactorAt
import Definitions.hex_e9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffRoots
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_ca.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCovPinNotIsXiDet
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_ExistsCovPinIff
import Definitions.hex_01.hex_f3.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OfBeforeProjector
import Definitions.hex_3f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneMapTypingsEquiv
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.OneMapRefCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeDeterminantCharacters
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (F : Face D A)
  (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
  (i : Fin D.R.m)
set_option maxHeartbeats 1000000

theorem GlobalTheory.OneMapRefCompare.one_map_typings_equiv :
    (R.Char F → FWTie T R κ v₀ →
      (∀ O : OMDat T.toCore R i Unit fun _ => A.μ0,
        O.Pins (κ i) (v₀ i (sg0 D A)) (iotaW T i) (T.x₀ ((i : ℕ) + 1) O.s0) →
        (∃ h, Reads O (v₀ i (sg0 D A)) h ∧ SecondPins O (κ i) (v₀ i (sg0 D A)) h) ∧
        (∀ cc, O.EquivAt (κ i) cc ↔ LevelLaw T R i O.hle O.hV (wtA (κ i)) (κ i).n O.lev2 cc) ∧
        (∃ u : O.c'.F, (∃ m : ℕ, 0 < m ∧ u ^ m = 1) ∧ (O.dδ ()).cδ = (O.dδ ()).eF u • 1 ∧
          ∀ h, Reads O (v₀ i (sg0 D A)) h → ∀ cc ph, GlobalTheory.PhaseRational.IdentityAt O (κ i) cc ph ↔
            (∀ k, ‖cc k‖ = 1) ∧ ‖ph‖ = 1 ∧ ∃ z ∈ Subgroup.center G, ∃ ze ∈ D.what₂.embLL.toRatAlgHom.fieldRange,
              (∃ m : ℕ, 0 < m ∧ ze ^ m = 1) ∧ ClassSum O (κ i) (v₀ i (sg0 D A)) cc h (κ i).n ((ze * u)⁻¹ * ph) z) ∧
        (∀ cc ph, O.EquivAt (κ i) cc → RationalLaw T R i O.hle O.hV (wtA (κ i)) (κ i).n (v₀ i (sg0 D A)) cc ph →
          O.PhRat (κ i) (v₀ i (sg0 D A)) cc ph) ∧
        (O.c'.F = D.what₂.embLL.toRatAlgHom.fieldRange → ∀ h, Reads O (v₀ i (sg0 D A)) h →
          ((∃ cc ph, O.OneMapOf (κ i) (v₀ i (sg0 D A)) cc ph) ↔ SecondAt O (κ i) (v₀ i (sg0 D A)) h))) ∧
      ∀ (c' : Coeff T.Q.l) (hle : T.Q.c.F ≤ c'.F) (hV : T.V ((i : ℕ) + 1) (sigB T hle) = Wc D i) jL lev c0' io dδ
        (Cl : Type) [Fintype Cl] (h : Cl → GA D (Vc D i)) La Nc gam vol ep w,
        LiftPins T R i (wtA (κ i)) (v₀ i (sg0 D A)) lev c0' io jL → CoverPins T R i dδ →
        ClassPins T R i c0' dδ h La Nc gam vol ep w →
        ∃ X : Extra (Cl := Cl) dδ,
          Reads (firstOf hle hV jL lev c0' io dδ h La Nc gam vol ep w (v₀ i (sg0 D A)) X) (v₀ i (sg0 D A)) h ∧
          (firstOf hle hV jL lev c0' io dδ h La Nc gam vol ep w (v₀ i (sg0 D A)) X).Pins (κ i) (v₀ i (sg0 D A)) (iotaW T i)
            (T.x₀ ((i : ℕ) + 1) (sigB T hle)) ∧
          (SecondAt (firstOf hle hV jL lev c0' io dδ h La Nc gam vol ep w (v₀ i (sg0 D A)) X) (κ i) (v₀ i (sg0 D A)) h ↔
            OneMapAt T R i hle hV (wtA (κ i)) (κ i).n (v₀ i (sg0 D A)) lev c0' io dδ h La Nc gam vol ep w)) ∧
    (FirstRow T R F κ v₀ i ↔ SecondRowField T R F κ v₀ i) ∧
    (OneMapRef T R F κ v₀ i → FirstRow T R F κ v₀ i) := by sorry

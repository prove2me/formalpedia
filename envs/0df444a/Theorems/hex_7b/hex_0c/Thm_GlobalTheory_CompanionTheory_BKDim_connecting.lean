-- Prove2me | Theorems.hex_7b.hex_0c.Thm_GlobalTheory_CompanionTheory_BKDim_connecting
-- name    : GlobalTheory.CompanionTheory.BKDim.connecting
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:37:02.943336+00:00
-- url     : https://prove2.me/theorems/7b0cf679-d1ec-517a-8007-a7a46afdcc35
-- title:
--   BKDim: connecting
-- statement:
--   The BKDim construction uses the connecting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/BlochKatoDimensionRightExact.lean#L569-L587
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/BlochKatoDimensionRightExact.lean#L569-L587

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_b6.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SurjectiveHalf
import Definitions.hex_5e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTmulOneOfFrobFixedOfMemFilZero
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_89.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OfShortExact
import Definitions.hex_68.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamSubrepQuotientAndStrictness
import Definitions.hex_f2.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BlochKatoDimensionRightExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BKDim
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] {O : Type} [CommRing O] [Algebra O LL]

theorem GlobalTheory.CompanionTheory.BKDim.connecting
    (h1 : ∀ (u : B) (w : BdR), ∃ (x : B) (y : BdR), y ∈ PD.Fil 0 ∧ x - PD.φ x = u ∧ PD.ι x - y = w)
    (h6 : LocalSituation.contCore PD) (hO : GoodO (Qp := Qp) LL O) (A : GRep G Qp LL O) :
    ∀ d₁ ∈ Dcris PD A.ρ, ∀ d₂ ∈ DdR PD A.ρ, ∃ (x : A.V ⊗[Qp] B) (y : A.V ⊗[Qp] BdR) (c : G → A.V),
      y ∈ FilV PD (LL := LL) (V := A.V) 0 ∧ x - φVB PD (LL := LL) (V := A.V) x = d₁ ∧
      ιV PD (LL := LL) (V := A.V) x - y = d₂ ∧ c ∈ finiteCocycles PD A.ρ ∧
      ∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD A.ρ g x - x := by sorry

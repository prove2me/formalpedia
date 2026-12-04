-- Prove2me | Theorems.hex_84.hex_a0.Thm_PositivityTheory_LocalTateOrthogonality_Orth_orthL_of
-- name    : PositivityTheory.LocalTateOrthogonality.Orth.orthL_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:57:16.03793+00:00
-- url     : https://prove2.me/theorems/84a07a26-7afe-508d-a248-d8f647b3d306
-- title:
--   Orth: orth L of
-- statement:
--   The Orth construction uses the orth L of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EulerCharacteristicCounts/ExistsCochain.lean#L192-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EulerCharacteristicCounts/ExistsCochain.lean#L192-L238

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBlochKatoCocycleOfCrysDeRhamPair
import Definitions.hex_c1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCoboundaryLift
import Definitions.hex_d9.hex_01.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_ExistsCochain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open PositivityTheory PositivityTheory.LocalTateOrthogonality PositivityTheory.LocalTateOrthogonality.Orth
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)

theorem PositivityTheory.LocalTateOrthogonality.Orth.orthL_of
    (hfund : ∀ (LL : Type) [Field LL] [Algebra Qp LL],
      (∀ (u : LL ⊗[Qp] B) (w : LL ⊗[Qp] BdR), ∃ (x : LL ⊗[Qp] B) (y : LL ⊗[Qp] BdR),
      y ∈ FilV PD (LL := LL) (V := LL) 0 ∧ x - φVB PD (LL := LL) (V := LL) x = u ∧
        ιV PD (LL := LL) (V := LL) x - y = w) ∧
      ∀ x : LL ⊗[Qp] B, φVB PD (LL := LL) (V := LL) x = x →
      ιV PD (LL := LL) (V := LL) x ∈ FilV PD (LL := LL) (V := LL) 0 → ∃ v : LL, x = v ⊗ₜ[Qp] (1 : B))
    (hlift : ∀ (LL : Type) [Field LL] [Algebra Qp LL] [TopologicalSpace LL] (O : Type) [CommRing O]
      [Algebra O LL], GoodO (Qp := Qp) LL O → ∀ A : GRep G Qp LL O, IsDR PD A.ρ →
      ∀ (c : G → A.V) (x : A.V ⊗[Qp] B), (∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD A.ρ g x - x) →
      x - φVB PD (LL := LL) (V := A.V) x ∈ Dcris PD A.ρ ∧ ∃ d ∈ DdR PD A.ρ,
        ιV PD (LL := LL) (V := A.V) x - d ∈ FilV PD (LL := LL) (V := A.V) 0)
    (hcont : LocalSituation.contCore PD) : GlobalTheory.CompanionTheory.LocDual.OrthL PD := by sorry

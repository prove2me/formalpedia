-- Prove2me | Theorems.hex_5f.hex_e3.Thm_SheetDecomposition_PF_ii_cst
-- name    : SheetDecomposition.PF.ii_cst
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:03:31.908154+00:00
-- url     : https://prove2.me/theorems/5fe3cd9a-761b-5c58-b188-6e0dd68b60a5
-- title:
--   PF: ii cst
-- statement:
--   The PF construction uses the ii cst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushPF.lean#L31-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushPF.lean#L31-L44

import Definitions.hex_2e.hex_82.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushPFc
import Definitions.hex_0a.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBridgeFull
import Definitions.hex_8a.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFsInvPow
import Definitions.hex_00.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalNef
import Definitions.hex_9c.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeGenericOfDegree
import Definitions.hex_1f.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDerived
import Definitions.hex_a6.hex_2f.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushPF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal intNum pointConeMap)
open GlobalTheory.CompanionTheory.Ar
open SheetDecomposition.PF
variable {K : Type} [Fintype K] {ι : K → Type} [∀ b, Fintype (ι b)] {K' : Type} [Fintype K'] {ι' : K' → Type}
  [∀ b, Fintype (ι' b)]

theorem SheetDecomposition.PF.ii_cst (hI : PB.Inputs) {II : IntersectionSystem} (hII : IsIntersectionSystem II) {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    {y : (Σ b, ι b) → Ω} {e : ℕ} (ha : IsArithVar (mCoordIdeal y) (e + 1)) (a : Fin e → K → ℤ) :
    II K ι (mCoordIdeal y) (e + 1) (Fin.snoc (α := fun _ => HermLine ι) (fun j => fsHerm ι (a j)) (cst ι)) = -inum ℚ y a := by sorry

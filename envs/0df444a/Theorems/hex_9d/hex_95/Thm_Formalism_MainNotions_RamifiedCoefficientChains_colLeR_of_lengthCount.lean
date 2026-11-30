-- Prove2me | Theorems.hex_9d.hex_95.Thm_Formalism_MainNotions_RamifiedCoefficientChains_colLeR_of_lengthCount
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.colLeR_of_lengthCount
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:41:57.048389+00:00
-- url     : https://prove2.me/theorems/9d95c87a-6527-4541-8e50-0355b903d8b3
-- title:
--   Ramified Coefficient Chains: col Le R of length Count
-- statement:
--   The Ramified Coefficient Chains construction uses the col Le R of length Count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsPosConstLagrangeCondition.lean#L284-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsPosConstLagrangeCondition.lean#L284-L356

import Mathlib
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_d0.hex_a7.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LagrangeIdealSgProof
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem Formalism.MainNotions.RamifiedCoefficientChains.colLeR_of_lengthCount [IsDomain O] [IsDiscreteValuationRing O] (hp0 : ((PD.p : ℕ) : O) ≠ 0)
    {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) (n r m S H e e' : ℕ) (hl : 2 ≤ PD.p)
    (hLift : F.LiftF PD e')
    (hB : MassData PD F n r m ((r : ℝ) * (S : ℝ) + 2 * (m : ℝ) * cD PD.p H) e) :
    ColLeR PD F (colBd 4 (3 / 2) PD.p n r m S H e e') := by sorry

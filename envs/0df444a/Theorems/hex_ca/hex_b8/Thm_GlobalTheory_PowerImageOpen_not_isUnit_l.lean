-- Prove2me | Theorems.hex_ca.hex_b8.Thm_GlobalTheory_PowerImageOpen_not_isUnit_l
-- name    : GlobalTheory.PowerImageOpen.not_isUnit_l
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:26:48.726135+00:00
-- url     : https://prove2.me/theorems/cab8f7ce-c3bd-4b09-83de-9705db1db120
-- title:
--   Power Image Open: not is Unit l
-- statement:
--   The Power Image Open construction uses the not is Unit l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralOfBounded.lean#L76-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralOfBounded.lean#L76-L96

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_a2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralOfBounded
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Topology Filter
open GlobalTheory GlobalTheory.PowerImageOpen
variable {l : ℕ} [Fact l.Prime] {LL : Type} [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL]
  {O : Type} [CommRing O] [Algebra O LL]

theorem GlobalTheory.PowerImageOpen.not_isUnit_l [IsDomain O] [IsDiscreteValuationRing O] [IsModuleTopology ℚ_[l] LL]
    (hinj : Function.Injective (algebraMap O LL))
    (ho : IsOpen (Set.range (algebraMap O LL))) : ¬ IsUnit (l : O) := by sorry

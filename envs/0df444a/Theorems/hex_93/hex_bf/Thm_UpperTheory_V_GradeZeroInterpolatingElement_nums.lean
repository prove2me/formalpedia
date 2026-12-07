-- Prove2me | Theorems.hex_93.hex_bf.Thm_UpperTheory_V_GradeZeroInterpolatingElement_nums
-- name    : UpperTheory.V.GradeZeroInterpolatingElement.nums
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:52.611979+00:00
-- url     : https://prove2.me/theorems/93bff911-07a4-5d1a-982d-592421190947
-- title:
--   Grade Zero Interpolating Element: nums
-- statement:
--   The Grade Zero Interpolating Element construction uses the nums property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/NumsZero.lean#L123-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/NumsZero.lean#L123-L168

import Definitions.hex_d2.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ResidueCharMemLevelPrimes
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_36.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcGalCount
import Definitions.hex_91.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_H1cZero
import Definitions.hex_c5.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcSpAct
import Definitions.hex_55.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcSpDim
import Definitions.hex_72.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcSpKer
import Definitions.hex_4d.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcScalDim
import Definitions.hex_9c.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcCycKFacts
import Definitions.hex_52.hex_63.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocallyConstantOfKernel
import Definitions.hex_1c.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_NumsZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement

theorem UpperTheory.V.GradeZeroInterpolatingElement.nums :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → CohomologyHyp → D.Nums := by sorry

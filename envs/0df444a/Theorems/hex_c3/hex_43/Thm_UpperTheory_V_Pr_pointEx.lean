-- Prove2me | Theorems.hex_c3.hex_43.Thm_UpperTheory_V_Pr_pointEx
-- name    : UpperTheory.V.Pr.pointEx
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:02:30.728318+00:00
-- url     : https://prove2.me/theorems/c3435181-8f06-5611-bc72-9ebe8e29e4ac
-- title:
--   Pr: point Ex
-- statement:
--   The Pr construction uses the point Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/PointEx.lean#L427-L439
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/PointEx.lean#L427-L439

import Definitions.hex_8c.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SecondThirdPrimeConditionTransferAlt
import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_8f.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_UnipTorsion
import Definitions.hex_e5.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_CurveNorm
import Definitions.hex_d5.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ZpowWNe
import Definitions.hex_65.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_LocRho
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_de.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGext
import Definitions.hex_78.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_PointEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.overlappingInstances false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V

theorem UpperTheory.V.Pr.pointEx :
    ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [UpperTheory.V.Fr.IsCoef l O] [Algebra ℤ_[l] O] (F : UpperTheory.V.Fr.Frame l (IsLocalRing.ResidueField O)) (n : ℕ) (T : UpperTheory.V.Pr.Setup F n), T.PointEx := by sorry

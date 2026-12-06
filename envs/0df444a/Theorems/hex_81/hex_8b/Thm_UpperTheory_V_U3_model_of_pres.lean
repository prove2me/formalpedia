-- Prove2me | Theorems.hex_81.hex_8b.Thm_UpperTheory_V_U3_model_of_pres
-- name    : UpperTheory.V.U3.model_of_pres
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:25:26.537317+00:00
-- url     : https://prove2.me/theorems/818bff2e-a8e6-5726-b109-c5eb2a4fabc2
-- title:
--   U3: model of pres
-- statement:
--   The U3 construction uses the model of pres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ModelOfPres.lean#L320-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ModelOfPres.lean#L320-L329

import Definitions.hex_af.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_IsLocPres
import Definitions.hex_9f.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_RhoKApply
import Definitions.hex_74.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_MopBase
import Definitions.hex_b9.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsTorusTwistEqLocalPointOfWeightedPres
import Definitions.hex_bb.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsDualNumberPointOfPointDerivationVanishing
import Definitions.hex_9f.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsBasePointDerivationOfWeightHomogeneous
import Definitions.hex_de.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsPointDerivationEmbEntryEqSmulMatEntry
import Definitions.hex_eb.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsSpanEntMonApproxOfMemWtPart
import Definitions.hex_34.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsOriginAndChartOfIsLocPres
import Definitions.hex_87.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsSurjectionUnivNormCondKerSpanNEq
import Definitions.hex_27.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsEqnsOfWeightedGenerators
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_3f.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_KerGen
import Definitions.hex_2c.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_HomogSpan
import Definitions.hex_f7.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_IsWRing
import Definitions.hex_28.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ChartAdd
import Definitions.hex_5c.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ChartGr
import Definitions.hex_b1.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_dvrFinite
import Definitions.hex_c1.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ModelOfPres
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.U3.Mop

theorem UpperTheory.V.U3.model_of_pres :
    ∀ {l : ℕ} [Fact l.Prime] {c : Coef l} {Γ H : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      {η : Γ →* ℤˣ} {Ψ : Γ →* (c.O)ˣ} {N : Set Γ} {ι : H →* Γ} {hι : Continuous ι}
      {U : Univ (GCond.noCondition c.O (η.comp ι) (Ψ.comp ι))} {I : Ideal U.R} {cc g₁ : Γ} (S : SRing N hι U I cc g₁) (B : Univ (BoxCond N ι hι U I)) (WB : WPres c.O ℤ (U.R ⧸ I)),
      l ≠ 2 → Marks η Ψ cc g₁ → LocGood U I → CharCont Ψ → (∀ g ∈ N, r0 η Ψ g = 1) →
      IsLocPres U I WB → BoxPres B WB → Nonempty (Model S (PadicAlgCl l)) := by sorry

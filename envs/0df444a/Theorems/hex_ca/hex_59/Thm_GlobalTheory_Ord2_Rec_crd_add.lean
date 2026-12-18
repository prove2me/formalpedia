-- Prove2me | Theorems.hex_ca.hex_59.Thm_GlobalTheory_Ord2_Rec_crd_add
-- name    : GlobalTheory.Ord2.Rec.crd_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T11:30:38.169151+00:00
-- url     : https://prove2.me/theorems/ca598904-5305-5432-bbab-0611f61572b1
-- title:
--   Rec: crd add
-- statement:
--   The Rec construction uses the crd add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsQuotientMapToGSProd.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsQuotientMapToGSProd.lean#L30-L35

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_c9.hex_59.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_NormLeOneOfIntegralInt
import Definitions.hex_9f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsQuotientMapToGSProd
import Theorems.hex_3c.hex_52.Thm_Formalism_L2_SG_Pf_LocVolPrim_crd_add
import Theorems.hex_8c.hex_9a.Thm_Formalism_L2_SG_Pf_crd_add
import Theorems.hex_62.hex_16.Thm_Formalism_MainNotions_LatticeVariant_crd_add
import Theorems.hex_5e.hex_a5.Thm_GlobalTheory_SW_crd_add
import Theorems.hex_f6.hex_be.Thm_MassDataLevelSSteps_LatW_crd_add
import Theorems.hex_46.hex_ee.Thm_PIW_MassDataColumns_crd_add
import Theorems.hex_bb.hex_f5.Thm_PI_SchurPlaces_Geo_crd_add
import Theorems.hex_5e.hex_07.Thm_PI_UnitaryGroupMassFormula_UJClassMass_crd_add
import Theorems.hex_cd.hex_30.Thm_PI_VolStabSW_FiniteThetaCoordinates_crd_add
import Theorems.hex_df.hex_73.Thm_PI_VolStabS_FiniteThetaCoordinates_crd_add
import Theorems.hex_77.hex_4c.Thm_PI_VolStabW_FiniteThetaCoordinates_crd_add
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.Rec
variable {l : ℕ} [Fact l.Prime] (c : Coef l)
variable {c}

theorem GlobalTheory.Ord2.Rec.crd_add {n : ℕ} (i : Ix c) {x y : Qbar l} (hx : x ∈ c.O) (hy : y ∈ c.O) :
    crd c n i (x + y) = crd c n i x + crd c n i y := by sorry

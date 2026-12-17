-- Prove2me | Theorems.hex_75.hex_1f.Thm_P2M_GlobalTheory_HeatRatio_Square_fam_B_zero_two_b3485df5a2b8
-- name    : P2M_GlobalTheory_HeatRatio_Square_fam_B_zero_two_b3485df5a2b8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:06:07.429011+00:00
-- url     : https://prove2.me/theorems/751f4b55-ea25-544e-a931-c18775f4146e
-- title:
--   P2 M Global Theory Heat Ratio Square fam B zero two b3485df5a2b8: P2 M Global Theory Heat Ratio Square fam B zero two b3485df5a2b8
-- statement:
--   The P2 M Global Theory Heat Ratio Square fam B zero two b3485df5a2b8 construction uses the P2 M Global Theory Heat Ratio Square fam B zero two b3485df5a2b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRatioTwoMul.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRatioTwoMul.lean#L27-L29

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_57.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRem
import Definitions.hex_b2.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordTensorDataFactorInclusionProjectionProps
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_e2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRatioTwoMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HeatRatio GlobalTheory.HeatRatio.Square
variable {R : Type} [CommRing R] [IsDomain R]

theorem P2M_GlobalTheory_HeatRatio_Square_fam_B_zero_two_b3485df5a2b8 (Q : DegPre R) : Q.famφB 0 2 = Q.famφB 0 3 := by sorry

alias «GlobalTheory».«HeatRatio».«Square».«famφB_zero_two» := P2M_GlobalTheory_HeatRatio_Square_fam_B_zero_two_b3485df5a2b8

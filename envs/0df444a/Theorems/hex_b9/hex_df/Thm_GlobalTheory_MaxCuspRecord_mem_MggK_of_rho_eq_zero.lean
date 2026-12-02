-- Prove2me | Theorems.hex_b9.hex_df.Thm_GlobalTheory_MaxCuspRecord_mem_MggK_of_rho_eq_zero
-- name    : GlobalTheory.MaxCuspRecord.mem_MggK_of_rho_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:18:09.58492+00:00
-- url     : https://prove2.me/theorems/b9dfaf4e-d1e3-516f-8560-fbeb81bcfb8f
-- title:
--   Max Cusp Record: mem Mgg K of rho eq zero
-- statement:
--   The Max Cusp Record construction uses the mem Mgg K of rho eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/MaximalCuspsNoLowCoefficientIffFourierJacobi.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/MaximalCuspsNoLowCoefficientIffFourierJacobi.lean#L12-L17

import Mathlib
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_a0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MemFormsLowCoeffsVanishIffFourierJacobiStatement
import Definitions.hex_c4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_PoincarePointwiseStatement
import Definitions.hex_33.hex_71.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LinkFD
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_75.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MaximalCuspsNoLowCoefficientIffFourierJacobi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions GlobalTheory.ArcCM GlobalTheory.Shares
open GlobalTheory GlobalTheory.MaxCuspRecord

theorem GlobalTheory.MaxCuspRecord.mem_MggK_of_rho_eq_zero {D : D7} (X : WeightFamilies.Prov D) (CR Tt cc : ℝ) (j : ℕ) (ka : WeightFamilies.Wt D j)
    (h0 : WeightFamilies.rho D j = 0) (F : X.Cusp j ka) : F ∈ WeightFamilies.MggK X CR Tt cc j ka := by sorry

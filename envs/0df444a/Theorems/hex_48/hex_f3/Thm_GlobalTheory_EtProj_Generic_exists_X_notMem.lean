-- Prove2me | Theorems.hex_48.hex_f3.Thm_GlobalTheory_EtProj_Generic_exists_X_notMem
-- name    : GlobalTheory.EtProj.Generic.exists_X_notMem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T00:42:41.468548+00:00
-- url     : https://prove2.me/theorems/48f331fc-0f53-5d70-87b9-c0c152f9bde3
-- title:
--   Generic: exists X not Mem
-- statement:
--   The Generic construction uses the exists X not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsGenericForms.lean#L36-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsGenericForms.lean#L36-L47

import Mathlib
import Definitions.hex_33.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FRatioSelf
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffCoverSpec
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_7f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RingKrullDimLeOfQuasiFinite
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ad.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCotangentBasis
import Definitions.hex_5b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgebraMapBasicOpen
import Definitions.hex_aa.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FRatioLinear
import Definitions.hex_4a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGenericForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechDR GlobalTheory.PD
set_option autoImplicit false
noncomputable section
open TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.EtProj GlobalTheory.EtProj.Generic
variable {N : ℕ}

theorem GlobalTheory.EtProj.Generic.exists_X_notMem (z : PSpace ℂ N) :
    ∃ l, (MvPolynomial.X l : MvPolynomial (Fin (N + 1)) ℂ) ∉ z.asHomogeneousIdeal.toIdeal := by sorry

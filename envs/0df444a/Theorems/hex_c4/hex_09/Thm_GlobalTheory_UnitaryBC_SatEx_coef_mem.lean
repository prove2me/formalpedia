-- Prove2me | Theorems.hex_c4.hex_09.Thm_GlobalTheory_UnitaryBC_SatEx_coef_mem
-- name    : GlobalTheory.UnitaryBC.SatEx.coef_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:44:52.287167+00:00
-- url     : https://prove2.me/theorems/c40962a9-383e-5e7c-bffe-1114e35849f9
-- title:
--   Sat Ex: coef mem
-- statement:
--   The Sat Ex construction uses the coef mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSatakeParameterDefiniteUnitaryInertPlace.lean#L147-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSatakeParameterDefiniteUnitaryInertPlace.lean#L147-L149

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_8d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSatakeParameterSphericalUnramifiedUnitary
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSatakeParameterDefiniteUnitaryInertPlace
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.CuspRep.LocEx Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.SatEx
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.UnitaryBC.SatEx.coef_mem (φ : UA E n → ℂ) (g : UA E n) :
    (fun y : infU E n => φ (g * (y : UA E n))) ∈ LinearMap.range (coefMap φ) := by sorry

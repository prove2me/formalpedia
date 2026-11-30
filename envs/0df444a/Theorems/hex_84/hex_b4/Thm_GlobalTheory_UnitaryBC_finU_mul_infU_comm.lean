-- Prove2me | Theorems.hex_84.hex_b4.Thm_GlobalTheory_UnitaryBC_finU_mul_infU_comm
-- name    : GlobalTheory.UnitaryBC.finU_mul_infU_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:23:47.979141+00:00
-- url     : https://prove2.me/theorems/84b48da2-3215-58ed-973d-ac5a3e90dae2
-- title:
--   Unitary BC: fin U mul inf U comm
-- statement:
--   The Unitary BC construction uses the fin U mul inf U comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteDimensionalDefiniteUnitaryLevelForms.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteDimensionalDefiniteUnitaryLevelForms.lean#L12-L18

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDimensionalDefiniteUnitaryLevelForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.UnitaryBC
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.UnitaryBC.finU_mul_infU_comm (k y : UA E n) (hk : k ∈ finU E n) (hy : y ∈ infU E n) : k * y = y * k := by sorry

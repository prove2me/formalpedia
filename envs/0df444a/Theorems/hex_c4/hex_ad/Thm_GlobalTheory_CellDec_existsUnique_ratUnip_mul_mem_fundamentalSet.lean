-- Prove2me | Theorems.hex_c4.hex_ad.Thm_GlobalTheory_CellDec_existsUnique_ratUnip_mul_mem_fundamentalSet
-- name    : GlobalTheory.CellDec.existsUnique_ratUnip_mul_mem_fundamentalSet
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:40:58.278278+00:00
-- url     : https://prove2.me/theorems/c4ad3837-1c69-56cf-941c-f432ede5bf5f
-- title:
--   Cell Dec: exists Unique rat Unip mul mem fundamental Set
-- statement:
--   The Cell Dec construction uses the exists Unique rat Unip mul mem fundamental Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueRatUnitriangularMulEntriesMemFundame.lean#L114-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueRatUnitriangularMulEntriesMemFundame.lean#L114-L139

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Definitions.hex_10.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueRatUnitriangularMulEntriesMemFundame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CellDec
open GlobalTheory.CellDec.RatUnip

theorem GlobalTheory.CellDec.existsUnique_ratUnip_mul_mem_fundamentalSet (E : Type) [Field E] [NumberField E] (n : ℕ) (u : GA E n)
    (hu : u ∈ GlobalTheory.CellDec.NA E n) :
    ∃! γ : GL (Fin n) E, γ ∈ GlobalTheory.SmGL.unipB E (Fin n) ∧ ∀ i j : Fin n, i < j →
      ((ratGL E n γ * u : GA E n) : Matrix (Fin n) (Fin n) (Ad E)) i j ∈ GroundTheory.Global.fundamentalSet E := by sorry

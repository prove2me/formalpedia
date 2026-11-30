-- Prove2me | Theorems.hex_86.hex_7a.Thm_GlobalTheory_CellDec_RatUnip_row_unique
-- name    : GlobalTheory.CellDec.RatUnip.row_unique
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:40:47.499535+00:00
-- url     : https://prove2.me/theorems/867a5fd0-a7c5-5e0f-8bce-4ce7c9a77be1
-- title:
--   Rat Unip: row unique
-- statement:
--   The Rat Unip construction uses the row unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueRatUnitriangularMulEntriesMemFundame.lean#L30-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueRatUnitriangularMulEntriesMemFundame.lean#L30-L62

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Definitions.hex_10.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueRatUnitriangularMulEntriesMemFundame
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.CellDec GlobalTheory.CellDec.RatUnip
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.CellDec.RatUnip.row_unique (w : Matrix (Fin n) (Fin n) (Ad E))
    (hl : ∀ i j, j < i → w i j = 0) (hd : ∀ i, w i i = 1) (i : Fin n) (r r' : Fin n → E)
    (h0 : ∀ k, k < i → r k = 0) (h0' : ∀ k, k < i → r' k = 0) (h1 : r i = 1) (h1' : r' i = 1)
    (hF : ∀ j, i < j → ∑ k, algebraMap E (Ad E) (r k) * w k j ∈ GroundTheory.Global.fundamentalSet E)
    (hF' : ∀ j, i < j → ∑ k, algebraMap E (Ad E) (r' k) * w k j ∈ GroundTheory.Global.fundamentalSet E) :
    r = r' := by sorry

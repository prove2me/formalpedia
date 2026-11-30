-- Prove2me | Theorems.hex_a3.hex_3a.Thm_GlobalTheory_LatHecke_ncard_subElem
-- name    : GlobalTheory.LatHecke.ncard_subElem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:26:02.213343+00:00
-- url     : https://prove2.me/theorems/a33a04c0-3fc5-5773-899f-8952a6e61490
-- title:
--   Lat Hecke: ncard sub Elem
-- statement:
--   The Lat Hecke construction uses the ncard sub Elem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ElementarySublatticesOfIndexDegreesQBinomial.lean#L130-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ElementarySublatticesOfIndexDegreesQBinomial.lean#L130-L170

import Mathlib
import Definitions.hex_b0.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FiniteResidueFieldPadicInt
import Definitions.hex_15.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_QBinomialSumCardQuotientSubspacesStatement
import Definitions.hex_cf.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementarySublatticesOfIndexDegreesQBinomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatHecke
open IsLocalRing
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] {r : ℕ}
variable [IsFractionRing O K]

theorem GlobalTheory.LatHecke.ncard_subElem [Finite (ResidueField O)] (L : Lat O K r) (j : ℕ) :
    (subElem j L).ncard = Nat.card
      {W : Submodule (ResidueField O) (Red L.1) // Module.finrank (ResidueField O) (Red L.1 ⧸ W) = j} := by sorry

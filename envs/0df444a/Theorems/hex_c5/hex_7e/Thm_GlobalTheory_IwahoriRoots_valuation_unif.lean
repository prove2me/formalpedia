-- Prove2me | Theorems.hex_c5.hex_7e.Thm_GlobalTheory_IwahoriRoots_valuation_unif
-- name    : GlobalTheory.IwahoriRoots.valuation_unif
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:17:46.798185+00:00
-- url     : https://prove2.me/theorems/c57ec8e2-86dc-4e77-82f0-77f02c29deb8
-- title:
--   Iwahori Roots: valuation unif
-- statement:
--   The Iwahori Roots construction uses the valuation unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitDiagOfLower.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitDiagOfLower.lean#L16-L20

import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_83.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IwahoriEigenvaluesOfNewton
import Definitions.hex_3a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDiagOfLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
noncomputable section
open GlobalTheory GlobalTheory.IwahoriRoots
open IsDedekindDomain
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {E : Type} [Field E]
  [Algebra O E] [IsFractionRing O E]

theorem GlobalTheory.IwahoriRoots.valuation_unif (ϖ : O) (hϖ : Irreducible ϖ) :
    (IsDiscreteValuationRing.maximalIdeal O).valuation E (algebraMap O E ϖ) = WithZero.exp (-1 : ℤ) := by sorry

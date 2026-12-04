-- Prove2me | Theorems.hex_bc.hex_66.Thm_GlobalTheory_ValConstOfPowEq_isLocalRing_of_integers
-- name    : GlobalTheory.ValConstOfPowEq.isLocalRing_of_integers
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:24:33.44873+00:00
-- url     : https://prove2.me/theorems/bc661603-8f00-5276-9570-e358bf01308a
-- title:
--   Val Const Of Pow Eq: is Local Ring of integers
-- statement:
--   The Val Const Of Pow Eq construction uses the is Local Ring of integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L63-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L63-L76

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ValConstOfPowEq
noncomputable section

theorem GlobalTheory.ValConstOfPowEq.isLocalRing_of_integers {C Γ₀ R : Type} [Field C] [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation C Γ₀} [CommRing R] [Algebra R C] (hv : v.Integers R) : IsLocalRing R := by sorry

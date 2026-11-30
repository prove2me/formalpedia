-- Prove2me | Theorems.hex_d0.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExG_SumEig_sum_eigProj
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ExG.SumEig.sum_eigProj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:53:29.014271+00:00
-- url     : https://prove2.me/theorems/d01a0455-d599-4356-b1db-2ec04ddce8c4
-- title:
--   Sum Eig: sum eig Proj
-- statement:
--   The Sum Eig construction uses the sum eig Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SumEigenProjectionsEqSelf.lean#L34-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SumEigenProjectionsEqSelf.lean#L34-L79

import Mathlib
import Definitions.hex_66.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigCoordApply
import Definitions.hex_37.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumEigenProjectionsEqSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open NumberField GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG GlobalTheory.CompanionTheory.Ar.Flat.ExG.SumEig

theorem GlobalTheory.CompanionTheory.Ar.Flat.ExG.SumEig.sum_eigProj (E : Type) [Field E] [NumberField E] (C : Type) [Field C] [CharZero C]
    [Fintype (E →+* C)] (hc : Fintype.card (E →+* C) = Module.finrank ℚ E)
    (M : Type) [AddCommGroup M] [Module C M] (ρ : 𝓞 E →+* Module.End C M) (y : M) :
    ∑ s, HT.eigProj ρ s y = y := by sorry

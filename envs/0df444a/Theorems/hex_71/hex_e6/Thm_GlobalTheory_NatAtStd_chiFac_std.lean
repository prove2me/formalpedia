-- Prove2me | Theorems.hex_71.hex_e6.Thm_GlobalTheory_NatAtStd_chiFac_std
-- name    : GlobalTheory.NatAtStd.chiFac_std
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:34:11.43732+00:00
-- url     : https://prove2.me/theorems/71e6a962-b2bf-5b7f-962f-e717f7f55ebd
-- title:
--   Nat At Std: chi Fac std
-- statement:
--   The Nat At Std construction uses the chi Fac std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisedFamilyStandardLatticesEqBaseVector.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisedFamilyStandardLatticesEqBaseVector.lean#L69-L71

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_70.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyStandardLatticesEqBaseVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.NatAtStd

theorem GlobalTheory.NatAtStd.chiFac_std (D : D7) (χ : TaylorLogMetric.IdE D → ℂ) (h : TaylorLogMetric.IsChi D χ) (a b : ℕ) :
    Base.chiFac χ a b (StandardLatticesGL3.stdL D a) (StandardLatticesGL3.stdL D b) = 1 := by sorry

-- Prove2me | Theorems.hex_a4.hex_dc.Thm_GlobalTheory_TameRel_wild_conj
-- name    : GlobalTheory.TameRel.wild_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:05:17.910126+00:00
-- url     : https://prove2.me/theorems/a4dcdaf2-d026-4eaf-b26d-f6ebf3a94220
-- title:
--   Tame Rel: wild conj
-- statement:
--   The Tame Rel construction uses the wild conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFrobeniusConjInertiaPowModWild.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFrobeniusConjInertiaPowModWild.lean#L11-L24

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_58.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepthZeroLabelsOfLabelLaws
import Definitions.hex_f2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFrobeniusConjInertiaPowModWild
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TameRel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain

theorem GlobalTheory.TameRel.wild_conj {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {A : ValuationSubring Ω} {s u : G E Ω} (hs : s ∈ Dec (F := E) A)
    (hu : ∀ y : Ω, y ≠ 0 → A.valuation (u y / y - 1) < 1) :
    ∀ y : Ω, y ≠ 0 → A.valuation ((s * u * s⁻¹) y / y - 1) < 1 := by sorry

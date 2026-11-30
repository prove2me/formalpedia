-- Prove2me | Theorems.hex_84.hex_18.Thm_GlobalTheory_SelmerFlat_Comp_span_p
-- name    : GlobalTheory.SelmerFlat.Comp.span_p
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:50:35.581938+00:00
-- url     : https://prove2.me/theorems/8418cf7d-2aed-5031-83b4-968c2d74c875
-- title:
--   Comp: span p
-- statement:
--   The Comp construction uses the span p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TypeChangeInjectiveCoefficients.lean#L253-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TypeChangeInjectiveCoefficients.lean#L253-L268

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TypeChangeInjectiveCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerFlat
variable (O : Type) {O' : Type} [CommRing O] [CommRing O'] [Algebra O O'] {ι : Type} (b : ι → O')
variable {O b} {A A' : Type} [AddCommGroup A] [Module O A] [AddCommGroup A'] [Module O' A']
open GlobalTheory.SelmerFlat.Comp
variable (S : Comp O b A A')

theorem GlobalTheory.SelmerFlat.Comp.span_p (hb : Gen O b) {X : Type} {T : Set (X → A)} {T' : Set (X → A')}
    (h : ∀ t' ∈ T', ∃ t ∈ T, t' = S.inc ∘ t ∧ ∃ d : O, d ≠ 0 ∧ ∀ x, d • t x = 0)
    {z : X → A'} (hz : z ∈ Submodule.span O' T') (a : ι) : S.p a ∘ z ∈ Submodule.span O T := by sorry

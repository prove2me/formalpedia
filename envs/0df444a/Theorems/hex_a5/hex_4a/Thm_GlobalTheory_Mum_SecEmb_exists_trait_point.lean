-- Prove2me | Theorems.hex_a5.hex_4a.Thm_GlobalTheory_Mum_SecEmb_exists_trait_point
-- name    : GlobalTheory.Mum.SecEmb.exists_trait_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:28:04.140505+00:00
-- url     : https://prove2.me/theorems/a54ac606-4850-52f0-8bb0-0a9f69a0c125
-- title:
--   Sec Emb: exists trait point
-- statement:
--   The Sec Emb construction uses the exists trait point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemEmbHOfClosed.lean#L14-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemEmbHOfClosed.lean#L14-L74

import Mathlib
import Definitions.hex_9b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupNonzeroLocusEmbH
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_0c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemEmbHOfClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.SecEmb

theorem GlobalTheory.Mum.SecEmb.exists_trait_point {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] (hR : Base R) (M : Modif R) (x : M.S)
    (hx : M.π x = closedPoint R) :
    ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsLocalRing W) (φ : R →+* W) (ξ : Sp W ⟶ M.S),
      GlobalTheory.LN.CDvr W ∧ Function.Injective φ ∧ IsLocalHom φ ∧ ξ ≫ M.π = spMap φ ∧ ξ (closedPoint W) = x := by sorry

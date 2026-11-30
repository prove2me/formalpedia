-- Prove2me | Theorems.hex_8e.hex_87.Thm_Formalism_MainNotions_ColumnSystems_Pf_span_single
-- name    : Formalism.MainNotions.ColumnSystems.Pf.span_single
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:18:13.443624+00:00
-- url     : https://prove2.me/theorems/8e8740b1-8cd4-4d9a-8698-bcbb2601c2b1
-- title:
--   Pf: span single
-- statement:
--   The Pf construction uses the span single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FockZeroRight.lean#L58-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FockZeroRight.lean#L58-L96

import Definitions.hex_7a.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PartnersFactorsOfKernelSmith
import Definitions.hex_10.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SmithPairing
import Definitions.hex_bb.hex_ec.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FockZeroRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.ColumnSystems.Pf.span_single {β E : Type} [DecidableEq β] [AddCommGroup E] [Module O E] (M : β → Submodule O E) (T : Finset β)
    (hM : ∀ b, b ∉ T → M b = ⊥) (n : β → ℕ) (al : ∀ b, Fin (n b) → E)
    (hspan : ∀ b, Submodule.span O (Set.range (al b)) = M b) :
    Submodule.span O (Set.range fun x : (Σ b : {b // b ∈ T}, Fin (n b.1)) =>
      (Pi.single x.1.1 (al x.1.1 x.2) : β → E)) = Submodule.pi Set.univ M := by sorry

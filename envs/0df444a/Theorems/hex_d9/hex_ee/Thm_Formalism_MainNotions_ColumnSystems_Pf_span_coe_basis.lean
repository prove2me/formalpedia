-- Prove2me | Theorems.hex_d9.hex_ee.Thm_Formalism_MainNotions_ColumnSystems_Pf_span_coe_basis
-- name    : Formalism.MainNotions.ColumnSystems.Pf.span_coe_basis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:18:35.225729+00:00
-- url     : https://prove2.me/theorems/d9ee157d-0513-4b3e-8917-e198ec1df578
-- title:
--   Pf: span coe basis
-- statement:
--   The Pf construction uses the span coe basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FockZeroRight.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FockZeroRight.lean#L14-L19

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

theorem Formalism.MainNotions.ColumnSystems.Pf.span_coe_basis {E : Type} [AddCommGroup E] [Module O E] (Λ : Submodule O E) {n : ℕ}
    (B : Module.Basis (Fin n) O Λ) : Submodule.span O (Set.range fun i => (B i : E)) = Λ := by sorry

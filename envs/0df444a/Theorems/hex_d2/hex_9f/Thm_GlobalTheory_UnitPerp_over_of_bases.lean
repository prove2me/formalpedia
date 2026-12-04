-- Prove2me | Theorems.hex_d2.hex_9f.Thm_GlobalTheory_UnitPerp_over_of_bases
-- name    : GlobalTheory.UnitPerp.over_of_bases
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:05:06.814951+00:00
-- url     : https://prove2.me/theorems/d29f4a24-07ce-5740-bfa2-8e9f20f1e56b
-- title:
--   Unit Perp: over of bases
-- statement:
--   The Unit Perp construction uses the over of bases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HasComplementOfBasis.lean#L151-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HasComplementOfBasis.lean#L151-L178

import Mathlib
import Definitions.hex_8a.hex_b9.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_UnitVectorOrthogonal
import Definitions.hex_fa.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnramifiedOfIsCMUnram
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_3b.hex_59.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__LandherrStIffLandherr_9fec213082f17e18
import Definitions.hex_15.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasComplementOfBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.BasicNotions.Examples₂ GlobalTheory.IndefiniteRowSideFullHecke.UnitVectorOrthogonal
open scoped Matrix
open GlobalTheory GlobalTheory.UnitPerp
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.UnitPerp.over_of_bases
    (H : ∀ (W : HSpace E) (M P Q : ℕ), OfKind W M P Q → ∃ b : Module.Basis (Fin M) E W.V,
      ∀ i j, W.hT (b i) (b j) = if i = j then sgn (negFrom M P i) else 0) :
    UnitVectorPerpOver E := by sorry

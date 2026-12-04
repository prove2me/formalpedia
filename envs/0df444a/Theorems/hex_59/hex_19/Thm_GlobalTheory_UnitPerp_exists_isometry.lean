-- Prove2me | Theorems.hex_59.hex_19.Thm_GlobalTheory_UnitPerp_exists_isometry
-- name    : GlobalTheory.UnitPerp.exists_isometry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:05:01.928763+00:00
-- url     : https://prove2.me/theorems/59197ad6-e986-5d7b-ab85-abd97ed944cd
-- title:
--   Unit Perp: exists isometry
-- statement:
--   The Unit Perp construction uses the exists isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HasComplementOfBasis.lean#L189-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HasComplementOfBasis.lean#L189-L246

import Mathlib
import Definitions.hex_8a.hex_b9.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_UnitVectorOrthogonal
import Definitions.hex_fa.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnramifiedOfIsCMUnram
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_3b.hex_59.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__LandherrStIffLandherr_9fec213082f17e18
import Definitions.hex_15.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasComplementOfBasis
import Theorems.hex_69.hex_ef.Thm_GlobalTheory_DefiniteMass_exists_isometry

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
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.LocalConjugacy
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] IsCMField.starRing

theorem GlobalTheory.UnitPerp.exists_isometry (hc : Formalism.HermitianLatticesTheory.IsCMUnram E) (W : Formalism.BasicNotions.HSpace E) {p q : ℕ}
    (hW : OfKind W W.rank p q) :
    ∃ e : W.V ≃ₗ[E] (Fin W.rank → E),
      ∀ x y, diagForm W.rank (negFrom W.rank p) (e x) (e y) = W.hT x y := by sorry

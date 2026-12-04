-- Prove2me | Theorems.hex_77.hex_06.Thm_GlobalTheory_UnitPerp_hasSignature_diagonal
-- name    : GlobalTheory.UnitPerp.hasSignature_diagonal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:11:56.006581+00:00
-- url     : https://prove2.me/theorems/7706ffbf-8bf2-5073-96cc-6e143406553a
-- title:
--   Unit Perp: has Signature diagonal
-- statement:
--   The Unit Perp construction uses the has Signature diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HasComplementOfBasis.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HasComplementOfBasis.lean#L33-L39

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

theorem GlobalTheory.UnitPerp.hasSignature_diagonal {n p q : ℕ} (h : n = p + q) : Formalism.UG.HasSignature
    (Matrix.diagonal fun a : Fin n => (sgn (negFrom n p a) : ℂ)) p q := by sorry

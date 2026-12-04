-- Prove2me | Theorems.hex_76.hex_ca.Thm_GlobalTheory_UnitPerp_ofKind_stdSpace
-- name    : GlobalTheory.UnitPerp.ofKind_stdSpace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:44:41.148146+00:00
-- url     : https://prove2.me/theorems/76cad777-5359-522d-aa16-2cbcb895643c
-- title:
--   Unit Perp: of Kind std Space
-- statement:
--   The Unit Perp construction uses the of Kind std Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HasComplementOfBasis.lean#L45-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HasComplementOfBasis.lean#L45-L57

import Mathlib
import Definitions.hex_8a.hex_b9.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_UnitVectorOrthogonal
import Definitions.hex_fa.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnramifiedOfIsCMUnram
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_3b.hex_59.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__LandherrStIffLandherr_9fec213082f17e18
import Definitions.hex_15.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasComplementOfBasis
import Theorems.hex_a1.hex_e1.Thm_P2M_Formalism_BasicNotions_Examples__star_isIntegral_8bceb60418dc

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

theorem GlobalTheory.UnitPerp.ofKind_stdSpace {n p q : ℕ} (h : n = p + q) :
    OfKind (stdSpace (E := E) star_isIntegral n (negFrom n p) p q) n p q := by sorry

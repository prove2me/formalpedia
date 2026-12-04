-- Prove2me | Theorems.hex_7d.hex_bf.Thm_GlobalTheory_NLink_BBSize_vdel_le_two_t
-- name    : GlobalTheory.NLink.BBSize.vdel_le_two_t
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:43:02.398648+00:00
-- url     : https://prove2.me/theorems/7dbf8de1-55d1-5086-abc5-6f49dabf4cfb
-- title:
--   BBSize: vdel le two t
-- statement:
--   The BBSize construction uses the vdel le two t property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonPlacePartLocalBoundLeMiddleRange.lean#L39-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonPlacePartLocalBoundLeMiddleRange.lean#L39-L49

import Mathlib
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_4e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonPlacePartLocalBoundLeMiddleRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
open GlobalTheory GlobalTheory.NLink GlobalTheory.NLink.BBSize
variable {D : D7}

theorem GlobalTheory.NLink.BBSize.vdel_le_two_t (i : D.nd.Loc) (h2 : D.nd.l i ∉ D.host.small) : (D.nd.vdel i : ℝ) ≤ 2 * D.R.t := by sorry

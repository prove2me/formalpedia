-- Prove2me | Theorems.hex_af.hex_68.Thm_GlobalTheory_CuspGeneric_WhitEq_dot_eLast
-- name    : GlobalTheory.CuspGeneric.WhitEq.dot_eLast
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:44:03.287775+00:00
-- url     : https://prove2.me/theorems/af68b578-9303-5d15-9dc7-3d1607bec838
-- title:
--   Whit Eq: dot e Last
-- statement:
--   The Whit Eq construction uses the dot e Last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IteratedColumnTransformEqGlobalWhittaker.lean#L104-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IteratedColumnTransformEqGlobalWhittaker.lean#L104-L110

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_4a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IteratedColumnTransformEqGlobalWhittaker
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep
noncomputable section
open MeasureTheory GroundTheory.Automorphic.FourierWhittaker
open GlobalTheory GlobalTheory.CuspGeneric GlobalTheory.CuspGeneric.WhitEq
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.CuspGeneric.WhitEq.dot_eLast {k : ℕ} (hk : k < a) (x : UnipotentBlockColumnIndex a k k → Ad E) :
    dot (eLast a k) x = pair (lastVec k) (fun i => x ((colIx hk).symm i)) := by sorry

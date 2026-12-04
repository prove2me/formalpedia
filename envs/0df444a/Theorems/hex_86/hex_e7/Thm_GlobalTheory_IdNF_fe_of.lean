-- Prove2me | Theorems.hex_86.hex_e7.Thm_GlobalTheory_IdNF_fe_of
-- name    : GlobalTheory.IdNF.fe_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:59:15.837284+00:00
-- url     : https://prove2.me/theorems/86e7a971-842a-5f3c-a481-2ba86096a61d
-- title:
--   Id NF: fe of
-- statement:
--   The Id NF construction uses the fe of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedFrameSelfNormalFormExistsProof.lean#L317-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedFrameSelfNormalFormExistsProof.lean#L317-L324

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_65.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHostFieldArithmeticConditionsProofStatement
import Definitions.hex_51.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFrameSelfNormalFormExistsProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions
open GlobalTheory GlobalTheory.IdNF
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.IdNF.fe_of {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {e f : Fin r → S.V}
    (hef : ∀ a b, S.hT (e a) (f b) = if a = b then 1 else 0) :
    ∀ a b, S.hT (f a) (e b) = if a = b then 1 else 0 := by sorry

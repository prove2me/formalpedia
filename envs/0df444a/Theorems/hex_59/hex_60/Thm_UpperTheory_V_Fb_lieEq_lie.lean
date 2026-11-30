-- Prove2me | Theorems.hex_59.hex_60.Thm_UpperTheory_V_Fb_lieEq_lie
-- name    : UpperTheory.V.Fb.lieEq_lie
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:01:40.460626+00:00
-- url     : https://prove2.me/theorems/5960a62e-df76-5a1e-b1e8-fdb881bc06e3
-- title:
--   Fb: lie Eq lie
-- statement:
--   The Fb construction uses the lie Eq lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelHeights/InfEmbGrpEq.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelHeights/InfEmbGrpEq.lean#L51-L56

import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_f2.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_InfEmbGrpEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Fb
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (a : ℕ)
variable {E a}

theorem UpperTheory.V.Fb.lieEq_lie (X Y : TR.Lie E a) :
    lieEq E a (TR.toL (Matrix.of X * Matrix.of Y) - TR.toL (Matrix.of Y * Matrix.of X)) = ⁅lieEq E a X, lieEq E a Y⁆ := by sorry

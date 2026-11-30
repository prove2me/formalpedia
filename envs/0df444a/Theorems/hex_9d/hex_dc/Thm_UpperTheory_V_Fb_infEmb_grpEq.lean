-- Prove2me | Theorems.hex_9d.hex_dc.Thm_UpperTheory_V_Fb_infEmb_grpEq
-- name    : UpperTheory.V.Fb.infEmb_grpEq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:01:37.151976+00:00
-- url     : https://prove2.me/theorems/9ddc6174-3d08-5051-9f2d-b66fe0be4a12
-- title:
--   Fb: inf Emb grp Eq
-- statement:
--   The Fb construction uses the inf Emb grp Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelHeights/InfEmbGrpEq.lean#L66-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelHeights/InfEmbGrpEq.lean#L66-L73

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

theorem UpperTheory.V.Fb.infEmb_grpEq (y : GL (Fin a) (TR.Rinf E)) : infEmb E a (grpEq E a y) = TR.infGL E a y := by sorry

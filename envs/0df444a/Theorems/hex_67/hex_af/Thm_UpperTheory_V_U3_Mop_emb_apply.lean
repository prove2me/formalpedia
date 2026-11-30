-- Prove2me | Theorems.hex_67.hex_af.Thm_UpperTheory_V_U3_Mop_emb_apply
-- name    : UpperTheory.V.U3.Mop.emb_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:38:04.521335+00:00
-- url     : https://prove2.me/theorems/67afba1b-f244-552f-9939-2c6b10143ab0
-- title:
--   Mop: emb apply
-- statement:
--   The Mop construction uses the emb apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/MopBase.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/MopBase.lean#L25-L27

import Definitions.hex_af.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_IsLocPres
import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueFixedPointOfAdicContraction
import Definitions.hex_74.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_MopBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.U3 UpperTheory.V.U3.Mop

theorem UpperTheory.V.U3.Mop.emb_apply {R : Type} [CommRing R] (x : GG 3 R) : emb x =
    if x.right = 1 then Matrix.fromBlocks x.mat 0 0 (theta x.left : Matrix (Fin 3) (Fin 3) R)
    else Matrix.fromBlocks 0 x.mat (theta x.left : Matrix (Fin 3) (Fin 3) R) 0 := by sorry

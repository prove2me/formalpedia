-- Prove2me | Theorems.hex_6e.hex_21.Thm_UpperTheory_V_Z_Kato_Sym_mvNear
-- name    : UpperTheory.V.Z.Kato.Sym.mvNear
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:14:08.172669+00:00
-- url     : https://prove2.me/theorems/6e213690-417d-4f09-9f6b-590537e29b8e
-- title:
--   Sym: mv Near
-- statement:
--   The Sym construction uses the mv Near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/SymmetricPowerSymbols/MvNear.lean#L57-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/SymmetricPowerSymbols/MvNear.lean#L57-L97

import Definitions.hex_ff.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SymExOf
import Definitions.hex_ae.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_CycSpec
import Definitions.hex_c7.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_ExistsAlgebraicClosureLift
import Definitions.hex_4b.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_MvNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym

theorem UpperTheory.V.Z.Kato.Sym.mvNear :
    UpperTheory.V.Z.Kato.Sym.MvNear := by sorry

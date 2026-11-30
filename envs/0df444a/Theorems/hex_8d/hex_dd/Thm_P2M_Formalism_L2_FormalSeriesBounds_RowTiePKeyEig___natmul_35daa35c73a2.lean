-- Prove2me | Theorems.hex_8d.hex_dd.Thm_P2M_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig___natmul_35daa35c73a2
-- name    : P2M_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig___natmul_35daa35c73a2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:35:41.512986+00:00
-- url     : https://prove2.me/theorems/8dddaf11-c696-525b-8c7f-236c6e33a032
-- title:
--   P2 M Formalism L2 Formal Series Bounds Row Tie PKey Eig   natmul 35daa35c73a2: P2 M Formalism L2 Formal Series Bounds Row Tie PKey Eig   natmul 35daa35c73a2
-- statement:
--   The P2 M Formalism L2 Formal Series Bounds Row Tie PKey Eig   natmul 35daa35c73a2 construction uses the P2 M Formalism L2 Formal Series Bounds Row Tie PKey Eig   natmul 35daa35c73a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigA.lean#L103-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigA.lean#L103-L104

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_55.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
open RowTiePE0 RowTiePKey RowTiePProj
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {n d : ℕ} (K : KeyData C V O n d)

theorem P2M_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig___natmul_35daa35c73a2 (m : ℕ) (y : O) : K.ρ ((m : O) * y) = (m : C) • K.ρ y := by sorry

alias «Formalism».«L2».«FormalSeriesBounds».«RowTiePKeyEig».«ρ_natmul» := P2M_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig___natmul_35daa35c73a2

-- Prove2me | Theorems.hex_c8.hex_dd.Thm_P2M_GlobalTheory_K5_GeoKummer_qq_pow_add__0be36986118a
-- name    : P2M_GlobalTheory_K5_GeoKummer_qq_pow_add__0be36986118a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T07:01:42.101475+00:00
-- url     : https://prove2.me/theorems/c8ddf900-9f70-5b2c-9ab6-63ed536f6d4d
-- title:
--   P2 M Global Theory K5 Geo Kummer qq pow add  0be36986118a: P2 M Global Theory K5 Geo Kummer qq pow add  0be36986118a
-- statement:
--   The P2 M Global Theory K5 Geo Kummer qq pow add  0be36986118a construction uses the P2 M Global Theory K5 Geo Kummer qq pow add  0be36986118a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerCocycleValueExpansionEqLogDerivSmul.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerCocycleValueExpansionEqLogDerivSmul.lean#L32-L35

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KaehlerDRootTwist
import Definitions.hex_be.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionKaehlerSpanDlogIndepStatement
import Definitions.hex_3b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmulKaehlerDReparametrizationEqStatement
import Definitions.hex_04.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCocycleValueExpansionEqLogDerivSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.GeoKummer
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem P2M_GlobalTheory_K5_GeoKummer_qq_pow_add__0be36986118a (T : Tower p Ω) (m k : ℕ) : T.qq (m + k) ^ p ^ k = T.qq m := by sorry

alias «GlobalTheory».«K5».«GeoKummer».«qq_pow_add'» := P2M_GlobalTheory_K5_GeoKummer_qq_pow_add__0be36986118a

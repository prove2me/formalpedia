-- Prove2me | Theorems.hex_cf.hex_91.Thm_GlobalTheory_FieldPair_IsEtTower_bijective_of_zero
-- name    : GlobalTheory.FieldPair.IsEtTower.bijective_of_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:53:19.933471+00:00
-- url     : https://prove2.me/theorems/cf91d5cc-f059-5975-afd1-60fa9027d467
-- title:
--   Is Et Tower: bijective of zero
-- statement:
--   The Is Et Tower construction uses the bijective of zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DominatesIffIsLocalHom.lean#L312-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DominatesIffIsLocalHom.lean#L312-L316

import Mathlib
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DominatesIffIsLocalHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair
variable {k K L : Type} [Field k] [Field K] [Field L]

theorem GlobalTheory.FieldPair.IsEtTower.bijective_of_zero {cK : k →+* K} {R : Subring K} {cL : k →+* L} {T : Subring L}
    {ι : R →+* T} {ψ : T →+* R} {τ : Fin 0 → T} (h : IsEtTower cK R cL T ι ψ τ) :
    Function.Bijective ψ := by sorry

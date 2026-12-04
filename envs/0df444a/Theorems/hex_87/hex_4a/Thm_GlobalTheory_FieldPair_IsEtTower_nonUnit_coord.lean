-- Prove2me | Theorems.hex_87.hex_4a.Thm_GlobalTheory_FieldPair_IsEtTower_nonUnit_coord
-- name    : GlobalTheory.FieldPair.IsEtTower.nonUnit_coord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:53:14.739291+00:00
-- url     : https://prove2.me/theorems/874a98e0-7bb9-5e16-bfd1-02324648bd18
-- title:
--   Is Et Tower: non Unit coord
-- statement:
--   The Is Et Tower construction uses the non Unit coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DominatesIffIsLocalHom.lean#L113-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DominatesIffIsLocalHom.lean#L113-L120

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

theorem GlobalTheory.FieldPair.IsEtTower.nonUnit_coord {cK : k →+* K} {R : Subring K} {cL : k →+* L} {T : Subring L}
    {r : ℕ} {ι : R →+* T} {ψ : T →+* R} {τ : Fin r → T} (h : IsEtTower cK R cL T ι ψ τ)
    (i : Fin r) : NonUnit T (τ i) := by sorry

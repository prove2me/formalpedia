-- Prove2me | Theorems.hex_5b.hex_db.Thm_UpperTheory_V_UnitaryThreeInertia_lt_diag
-- name    : UpperTheory.V.UnitaryThreeInertia.lt_diag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:12:29.669307+00:00
-- url     : https://prove2.me/theorems/5bdb3d5d-a5c0-599c-a3e1-84b0f0328a38
-- title:
--   Unitary Three Inertia: lt diag
-- statement:
--   The Unitary Three Inertia construction uses the lt diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/LtDiag.lean#L126-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/LtDiag.lean#L126-L132

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_84.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LtDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia

theorem UpperTheory.V.UnitaryThreeInertia.lt_diag :
    ∀ {R : Type} [CommRing R] [Finite R], ∃ (B : Subgroup (GG 3 R)) (dg : B →* GG 3 R),
      (∀ x : GG 3 R, x ∈ B ↔ ∀ a b, wt a b < 0 → x.mat a b = 0) ∧
      ∀ x : B, (dg x).right = (x : GG 3 R).right ∧ (dg x).mat = Matrix.diagonal fun a => (x : GG 3 R).mat a a := by sorry

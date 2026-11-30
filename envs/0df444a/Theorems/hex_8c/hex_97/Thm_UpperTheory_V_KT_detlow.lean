-- Prove2me | Theorems.hex_8c.hex_97.Thm_UpperTheory_V_KT_detlow
-- name    : UpperTheory.V.KT.detlow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:20:39.714707+00:00
-- url     : https://prove2.me/theorems/8c97af4d-d661-51b9-acf9-e916838a4bf5
-- title:
--   KT: detlow
-- statement:
--   The KT construction uses the detlow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Detlow.lean#L36-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Detlow.lean#L36-L81

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_2d.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Grampd
import Definitions.hex_49.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_RealVec
import Definitions.hex_86.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Gramdet
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Rypos
import Definitions.hex_ab.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Detlow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V UpperTheory.V.KT
open scoped ComplexOrder

theorem UpperTheory.V.KT.detlow :
    ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (N : ℕ) (h : HS L N), h ∈ Ry L N →
    1 ≤ (I0 L N : ℝ) * ∏ w, (mat h w).det.re := by sorry

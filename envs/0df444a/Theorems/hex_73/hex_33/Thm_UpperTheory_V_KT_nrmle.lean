-- Prove2me | Theorems.hex_73.hex_33.Thm_UpperTheory_V_KT_nrmle
-- name    : UpperTheory.V.KT.nrmle
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:53:10.082328+00:00
-- url     : https://prove2.me/theorems/7333dcc9-823a-4be4-940b-be666559925c
-- title:
--   KT: nrmle
-- statement:
--   The KT construction uses the nrmle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/DetPull.lean#L35-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/DetPull.lean#L35-L86

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Rypos
import Definitions.hex_ab.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Detlow
import Definitions.hex_cd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Hadam
import Definitions.hex_2c.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_DetPull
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

theorem UpperTheory.V.KT.nrmle :
    ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (N : ℕ) (h : HS L N) (A : Matrix (Fin N) (Fin N) (𝓞 L)),
    h ∈ Ry L N → ColsMin A h → A.det ≠ 0 →
    nrmDet A ≤ I0 L N ∧ ∀ w, (mat (pull A h) w).PosSemidef ∧ (∀ a, (mat (pull A h) w a a).re ≤ 1) ∧
      1 ≤ (I0 L N : ℝ) * ‖(mat (pull A h) w).det‖ := by sorry

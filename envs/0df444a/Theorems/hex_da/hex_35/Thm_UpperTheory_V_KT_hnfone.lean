-- Prove2me | Theorems.hex_da.hex_35.Thm_UpperTheory_V_KT_hnfone
-- name    : UpperTheory.V.KT.hnfone
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:20:23.842478+00:00
-- url     : https://prove2.me/theorems/da35c867-3d43-49a3-95e5-84a3edf073ea
-- title:
--   KT: hnfone
-- statement:
--   The KT construction uses the hnfone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Hnfone.lean#L8-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Hnfone.lean#L8-L66

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_f0.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Scinv
import Definitions.hex_a2.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Hnfeq
import Definitions.hex_94.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Hnfone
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

theorem UpperTheory.V.KT.hnfone :
    ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (I : ℕ), 0 < I →
    ∃ S : Finset (Matrix (Fin N) (Fin N) (𝓞 L)), S.card ≤ I ^ (dd L N * N) ∧ ∀ A : Matrix (Fin N) (Fin N) (𝓞 L), A.det ≠ 0 → nrmDet A = I →
      ∃ g : Gm L N, (g : Matrix (Fin N) (Fin N) (𝓞 L)) * A ∈ S := by sorry

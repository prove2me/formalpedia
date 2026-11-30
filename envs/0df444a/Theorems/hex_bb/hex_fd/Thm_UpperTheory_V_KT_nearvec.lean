-- Prove2me | Theorems.hex_bb.hex_fd.Thm_UpperTheory_V_KT_nearvec
-- name    : UpperTheory.V.KT.nearvec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:35:56.905898+00:00
-- url     : https://prove2.me/theorems/bbfdcc6c-0dcf-4708-bcd9-379f65a20ff0
-- title:
--   KT: nearvec
-- statement:
--   The KT construction uses the nearvec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Nearvec.lean#L9-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Nearvec.lean#L9-L38

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_f0.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Scinv
import Definitions.hex_4a.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Nearcoord
import Definitions.hex_e2.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Cntconj
import Definitions.hex_6e.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Nearvec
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

theorem UpperTheory.V.KT.nearvec :
    ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (N : ℕ) (A : Matrix (Fin N) (Fin N) (𝓞 L)), A.det ≠ 0 →
    (nearVec A).Finite ∧ (nearVec A).ncard ≤ (2 * RR L N + 1) ^ dd L N := by sorry

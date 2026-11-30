-- Prove2me | Theorems.hex_b4.hex_82.Thm_UpperTheory_V_KT_Sx_smul_val
-- name    : UpperTheory.V.KT.Sx.smul_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:19:36.597619+00:00
-- url     : https://prove2.me/theorems/b4821e63-6bd6-565d-9e3f-9fd89a006468
-- title:
--   Sx: smul val
-- statement:
--   The Sx construction uses the smul val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/SmulNeZeroLat.lean#L88-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/SmulNeZeroLat.lean#L88-L89

import Definitions.hex_31.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulStrictMono
import Definitions.hex_97.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_NerveFaceClosed
import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Theorems.hex_0b.hex_66.Thm_UpperTheory_V_KH_Chain_smul_val
import Theorems.hex_3b.hex_60.Thm_UpperTheory_V_KT_Cell_smul_val
import Theorems.hex_37.hex_11.Thm_UpperTheory_V_KT_Simp_smul_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.KT
variable (L : Type) [Field L] [NumberField L] (N : ℕ)
variable {L N}
variable (L N)
variable {L N}
variable (L N)
variable {L N}

theorem UpperTheory.V.KT.Sx.smul_val {p : ℕ} (g : Gm L N) (t : Sx L N p) (j : Fin (p + 1)) :
    (g • t).1 j = g • t.1 j := by sorry

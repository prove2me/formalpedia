-- Prove2me | Theorems.hex_cc.hex_8d.Thm_Formalism_L2_SG_LsDatumA_mul_cornerM
-- name    : Formalism.L2.SG.LsDatumA.mul_cornerM
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:32:49.750338+00:00
-- url     : https://prove2.me/theorems/cc8d9d0c-5cac-5431-9fdc-9bdfff17bcd9
-- title:
--   Ls Datum A: mul corner M
-- statement:
--   The Ls Datum A construction uses the mul corner M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumAGram.lean#L87-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumAGram.lean#L87-L93

import Mathlib
import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_7b.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumA
import Definitions.hex_75.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumAGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumA
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}

theorem Formalism.L2.SG.LsDatumA.mul_cornerM (c : E) (N : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (k b : Fin (r + 1)) :
    (N * cornerM (r := r) c) k b = if b = Fin.last r then N k (Fin.last r) * c else 0 := by sorry

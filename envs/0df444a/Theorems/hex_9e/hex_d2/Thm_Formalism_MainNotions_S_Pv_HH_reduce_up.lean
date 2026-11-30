-- Prove2me | Theorems.hex_9e.hex_d2.Thm_Formalism_MainNotions_S_Pv_HH_reduce_up
-- name    : Formalism.MainNotions.S.Pv.HH.reduce_up
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:40:21.222941+00:00
-- url     : https://prove2.me/theorems/9ed23189-48f5-5565-9887-3ea09023dc8f
-- title:
--   HH: reduce up
-- statement:
--   The HH construction uses the reduce up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/HHRed.lean#L67-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/HHRed.lean#L67-L80

import Definitions.hex_63.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_HHInt
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Definitions.hex_4c.hex_e0.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_CoveringOfTransferenceVariant
import Definitions.hex_46.hex_07.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_DetMulEqSumProdMulDetSubmatrix
import Definitions.hex_c1.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_HHRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.HH
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem Formalism.MainNotions.S.Pv.HH.reduce_up {N : ℕ} (U : Matrix (Fin N) (Fin N) D.host.E) (hU : IsUpUni U) :
    ∃ B : Matrix (Fin N) (Fin N) (𝓞 D.host.E), (∀ a b, b < a → B a b = 0) ∧ (∀ a, B a a = 1) ∧
      ∀ i j, (U * B.map (fun x => (x : D.host.E))) i j ∈ boxS D := by sorry

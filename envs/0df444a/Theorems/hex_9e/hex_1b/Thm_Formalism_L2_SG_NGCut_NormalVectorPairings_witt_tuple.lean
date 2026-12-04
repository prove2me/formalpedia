-- Prove2me | Theorems.hex_9e.hex_1b.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_witt_tuple
-- name    : Formalism.L2.SG.NGCut.NormalVectorPairings.witt_tuple
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:05:06.372537+00:00
-- url     : https://prove2.me/theorems/9e1b73e1-f28f-50fb-be67-091ac30d7b13
-- title:
--   Normal Vector Pairings: witt tuple
-- statement:
--   The Normal Vector Pairings construction uses the witt tuple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupMUIndep.lean#L15-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupMUIndep.lean#L15-L56

import Mathlib
import Definitions.hex_ca.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FlagOfUpUni
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_cd.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupMUIndep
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
open Module Matrix
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem Formalism.L2.SG.NGCut.NormalVectorPairings.witt_tuple {ι : Type} [Fintype ι] (x y : ι → S.V) (hx : LinearIndependent E x) (hy : LinearIndependent E y)
    (hG : ∀ i j, S.hT (x i) (x j) = S.hT (y i) (y j)) :
    ∃ g : S.V ≃ₗ[E] S.V, g ∈ Formalism.HermitianLatticesTheory.isom S.hT ∧ ∀ i, g (x i) = y i := by sorry

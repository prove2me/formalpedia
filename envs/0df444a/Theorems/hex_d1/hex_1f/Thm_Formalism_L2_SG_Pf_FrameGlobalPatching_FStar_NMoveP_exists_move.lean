-- Prove2me | Theorems.hex_d1.hex_1f.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_NMoveP_exists_move
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.NMoveP.exists_move
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:15:25.563928+00:00
-- url     : https://prove2.me/theorems/d11f6a39-439c-56c2-aec0-e5a88d751cf3
-- title:
--   NMove P: exists move
-- statement:
--   The NMove P construction uses the exists move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarNMove.lean#L79-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarNMove.lean#L79-L306

import Mathlib
import Definitions.hex_0a.hex_c9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarFwd
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
import Definitions.hex_8a.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarNMove
import Theorems.hex_f0.hex_65.Thm_Formalism_FourierDecayAlt_P_AveragedKernelSums_orth
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.NMoveP
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)
variable {S} {r : ℕ}
variable (S)

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.NMoveP.exists_move {T T' : E} (F : FlagG S r T) (P Q : FlagG S r T')
    (hZ : Zhat F P = Zhat F Q) (hG : Gflag F Q ≠ 0)
    (hom : ∀ c : Fin (r + 1) → E, (∀ a, S.hT (F.e a) (∑ b, c b • P.fvec b) = 0) →
      ∑ b, c b • (Q.fvec b - P.fvec b) ∈ F.X) :
    ∃ n : S.V ≃ₗ[E] S.V, (∀ x y, S.hT (n x) (n y) = S.hT x y) ∧ (∀ i, n (F.fvec i) = F.fvec i) ∧
      (∀ b, n (P.fvec b) = Q.fvec b) ∧ (∀ x ∈ orth S F.X, n x - x ∈ F.X) := by sorry

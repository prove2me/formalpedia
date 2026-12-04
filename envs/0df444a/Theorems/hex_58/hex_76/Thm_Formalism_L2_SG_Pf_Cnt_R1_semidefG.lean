-- Prove2me | Theorems.hex_58.hex_76.Thm_Formalism_L2_SG_Pf_Cnt_R1_semidefG
-- name    : Formalism.L2.SG.Pf.Cnt.R1.semidefG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:56:38.274156+00:00
-- url     : https://prove2.me/theorems/58765bb2-b26b-59fd-8d7d-d62cb373bedb
-- title:
--   R1: semidef G
-- statement:
--   The R1 construction uses the semidef G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/SemidefG.lean#L46-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/SemidefG.lean#L46-L95

import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_2d.hex_49.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_WeightPositive
import Definitions.hex_83.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SemidefG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.MainNotions.S
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R1
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : Formalism.BasicNotions.HSpace E) {r : ℕ}
variable {S}
variable (e y : Fin r → S.V) (z : S.V) (N : ℕ)
variable {e y z N}

theorem Formalism.L2.SG.Pf.Cnt.R1.semidefG (h : Dual e y z N) (hN : 0 < N) (τ : E →+* ℂ) (hτ : ∀ a, τ (star a) = starRingEnd ℂ (τ a))
    {p' : ℕ} (hsig : Formalism.UG.HasSignature (S.gram.map τ) p' (r + 1)) (w : S.V) (hw : IsW e y z w) :
    0 ≤ (τ (S.hT w w)).re := by sorry

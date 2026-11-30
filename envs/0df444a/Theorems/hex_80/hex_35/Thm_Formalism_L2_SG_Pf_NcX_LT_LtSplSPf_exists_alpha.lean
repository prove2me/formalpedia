-- Prove2me | Theorems.hex_80.hex_35.Thm_Formalism_L2_SG_Pf_NcX_LT_LtSplSPf_exists_alpha
-- name    : Formalism.L2.SG.Pf.NcX.LT.LtSplSPf.exists_alpha
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:33:39.0705+00:00
-- url     : https://prove2.me/theorems/80359c54-10ec-5fdf-9879-8c38e208911d
-- title:
--   Lt Spl SPf: exists alpha
-- statement:
--   The Lt Spl SPf construction uses the exists alpha property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXSplSPf.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXSplSPf.lean#L41-L46

import Mathlib
import Definitions.hex_35.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXSplS
import Definitions.hex_fe.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXSplSPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Polynomial
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.LT
open Formalism.L2.SG.Pf.NcX.LT.LtSplSPf
variable {F E : Type} [Field F] [Field E] [Algebra F E] [CharZero E]

theorem Formalism.L2.SG.Pf.NcX.LT.LtSplSPf.exists_alpha (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x) (hmov : ∃ y, σ y ≠ y) :
    ∃ α : E, α ≠ 0 ∧ σ α = -α := by sorry

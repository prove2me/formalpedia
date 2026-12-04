-- Prove2me | Theorems.hex_8c.hex_6a.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_omB_conv
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS.omB_conv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:19:22.590008+00:00
-- url     : https://prove2.me/theorems/8c6a9f4d-2b7b-51c3-9995-03a6f65012d2
-- title:
--   Bwd Beta S: om B conv
-- statement:
--   The Bwd Beta S construction uses the om B conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBwdBetaS.lean#L203-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBwdBetaS.lean#L203-L211

import Mathlib
import Definitions.hex_04.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaK
import Definitions.hex_65.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmLocPf
import Definitions.hex_d7.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarGlob
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f5.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaS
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
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS
open OmP
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS.omB_conv (β : S.V ≃ₗ[E] S.V) {X : Submodule E S.V} {G₁ G₂ Ω'₁ Ω'₂ : S.V} {d₁ d₂ : E} (hd₁ : d₁ ≠ 0)
    (hd₂ : d₂ ≠ 0) (e1 : Ω'₁ = d₁⁻¹ • G₁) (e2 : Ω'₂ = d₂⁻¹ • G₂) (hO : d₂ • β G₁ - d₁ • G₂ ∈ X) :
    β Ω'₁ - Ω'₂ ∈ X := by sorry

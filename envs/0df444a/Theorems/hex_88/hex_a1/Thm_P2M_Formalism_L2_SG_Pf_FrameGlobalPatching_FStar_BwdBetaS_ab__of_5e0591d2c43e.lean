-- Prove2me | Theorems.hex_88.hex_a1.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_ab__of_5e0591d2c43e
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_ab__of_5e0591d2c43e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:19:31.095852+00:00
-- url     : https://prove2.me/theorems/88a1785e-7af5-5084-aaaf-bfea3b34b60f
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar Bwd Beta S ab  of 5e0591d2c43e: P2 M Formalism L2 SG Pf Frame Global Patching FStar Bwd Beta S ab  of 5e0591d2c43e
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar Bwd Beta S ab  of 5e0591d2c43e construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar Bwd Beta S ab  of 5e0591d2c43e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBwdBetaS.lean#L184-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBwdBetaS.lean#L184-L201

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

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_ab__of_5e0591d2c43e {TA T' : E} (A : FlagG S r TA) (B₁ B₂ : FlagG S r T') (β : S.V ≃ₗ[E] S.V)
    {x₁' x₂'' Ω'₁ Ω'₂ : S.V} {a' b' σ : E} (hβx : β x₁' ∈ B₂.X) (hx₂ : x₂'' ∈ B₂.X) (hβz : β B₁.z = B₂.z)
    (hω : Ω'₂ - σ • A.z ∈ A.X) (hβΩ : β Ω'₁ - Ω'₂ ∈ B₂.X)
    (h2 : (x₂'' + b' • (B₂.z + T' • Ω'₂)) - β (x₁' + a' • (B₁.z + T' • Ω'₁)) ∈ B₂.X)
    (hli : LinearIndependent E (Sum.elim B₂.fvec A.fvec)) : a' = b' := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«BwdBetaS».«ab'_of» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_ab__of_5e0591d2c43e

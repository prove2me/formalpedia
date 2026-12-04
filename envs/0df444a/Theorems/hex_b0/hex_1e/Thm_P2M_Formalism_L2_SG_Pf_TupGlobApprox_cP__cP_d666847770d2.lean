-- Prove2me | Theorems.hex_b0.hex_1e.Thm_P2M_Formalism_L2_SG_Pf_TupGlobApprox_cP__cP_d666847770d2
-- name    : P2M_Formalism_L2_SG_Pf_TupGlobApprox_cP__cP_d666847770d2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:54:31.840686+00:00
-- url     : https://prove2.me/theorems/b01e06d5-7635-59c2-b2d9-5c5c791a52e0
-- title:
--   P2 M Formalism L2 SG Pf Tup Glob Approx c P  c P d666847770d2: P2 M Formalism L2 SG Pf Tup Glob Approx c P  c P d666847770d2
-- statement:
--   The P2 M Formalism L2 SG Pf Tup Glob Approx c P  c P d666847770d2 construction uses the P2 M Formalism L2 SG Pf Tup Glob Approx c P  c P d666847770d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MapInvMul.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MapInvMul.lean#L62-L66

import Definitions.hex_d6.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CloseOfTarget
import Definitions.hex_ff.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MapInvMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupGlobApprox
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.ProdEApprox Formalism.L2.SG.Pf.PCount
variable {E : Type*} [Field E] {K : Type*} [CommRing K] (ψ : E →+* K) {r : ℕ}
variable {cv cv' : Fin (r + 1) → K} (hcv : ∀ a, cv a * cv' a = 1) {L₁ U₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
  (hL₁ : IsLo L₁) (hU₁ : IsUp U₁)
include hcv hL₁ hU₁

theorem P2M_Formalism_L2_SG_Pf_TupGlobApprox_cP__cP_d666847770d2 : cP' ψ cv' L₁ * cP ψ cv L₁ = 1 := by sorry

alias «Formalism».«L2».«SG».«Pf».«TupGlobApprox».«cP'_cP» := P2M_Formalism_L2_SG_Pf_TupGlobApprox_cP__cP_d666847770d2

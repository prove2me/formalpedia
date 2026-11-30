-- Prove2me | Theorems.hex_95.hex_2c.Thm_P2M_Formalism_L2_SG_Pf_NcX_IntWittAlg_mul_mem__a50398a5ce23
-- name    : P2M_Formalism_L2_SG_Pf_NcX_IntWittAlg_mul_mem__a50398a5ce23
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:59:26.487899+00:00
-- url     : https://prove2.me/theorems/952c69f6-3a14-50b1-ba04-1208056dc184
-- title:
--   P2 M Formalism L2 SG Pf Nc X Int Witt Alg mul mem  a50398a5ce23: P2 M Formalism L2 SG Pf Nc X Int Witt Alg mul mem  a50398a5ce23
-- statement:
--   The P2 M Formalism L2 SG Pf Nc X Int Witt Alg mul mem  a50398a5ce23 construction uses the P2 M Formalism L2 SG Pf Nc X Int Witt Alg mul mem  a50398a5ce23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXIntWittAlg.lean#L137-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXIntWittAlg.lean#L137-L140

import Mathlib
import Definitions.hex_9a.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittSt
import Definitions.hex_cc.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.IntWittAlg
open Matrix Formalism.UG
variable {S : Type} [CommRing S] (O : Subring S)

theorem P2M_Formalism_L2_SG_Pf_NcX_IntWittAlg_mul_mem__a50398a5ce23 {n : ℕ} (M N : Matrix (Fin n) (Fin n) S) (hM : ∀ i j, M i j ∈ O) (hN : ∀ i j, N i j ∈ O)
    (i j : Fin n) : (M * N) i j ∈ O := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcX».«IntWittAlg».«mul_mem'» := P2M_Formalism_L2_SG_Pf_NcX_IntWittAlg_mul_mem__a50398a5ce23

-- Prove2me | Theorems.hex_8c.hex_7c.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_cT_mem
-- name    : Formalism.L2.SG.Pf.NcX.IntWittAlg.cT_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:39:03.790156+00:00
-- url     : https://prove2.me/theorems/8c7c068d-c63d-5f82-81e7-b6b16805728c
-- title:
--   Int Witt Alg: c T mem
-- statement:
--   The Int Witt Alg construction uses the c T mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXIntWittAlg.lean#L154-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXIntWittAlg.lean#L154-L157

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
variable (s : S →+* S) (hsO : ∀ z ∈ O, s z ∈ O)
include hsO

theorem Formalism.L2.SG.Pf.NcX.IntWittAlg.cT_mem {n : ℕ} (M : Matrix (Fin n) (Fin n) S) (hM : ∀ i j, M i j ∈ O) (i j : Fin n) :
    cT s M i j ∈ O := by sorry

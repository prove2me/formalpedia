-- Prove2me | Theorems.hex_ce.hex_12.Thm_Formalism_L2_SG_LocVolKap_rhoV_smul
-- name    : Formalism.L2.SG.LocVolKap.rhoV_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:53:40.595062+00:00
-- url     : https://prove2.me/theorems/ce12fe33-c845-5319-a026-6bb947545f3f
-- title:
--   Loc Vol Kap: rho V smul
-- statement:
--   The Loc Vol Kap construction uses the rho V smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolKap.lean#L134-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolKap.lean#L134-L137

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_2a.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolKap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocVolKap
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable (I : Formalism.MainNotions.S.AutInst) (v : HeightOneSpectrum (𝓞 I.F))

theorem Formalism.L2.SG.LocVolKap.rhoV_smul (t : I.E ⊗[I.F] Af I.F) (a : Fin I.n → I.E ⊗[I.F] Af I.F) :
    rhoV I v (t • a) = rhoE I v t • rhoV I v a := by sorry

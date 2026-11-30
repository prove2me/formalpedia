-- Prove2me | Theorems.hex_bd.hex_8a.Thm_Formalism_L2_SG_LocVolKap_fmat_inv_mul
-- name    : Formalism.L2.SG.LocVolKap.fmat_inv_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:53:09.681554+00:00
-- url     : https://prove2.me/theorems/bd8ac143-2387-58a0-af32-44553a3e3812
-- title:
--   Loc Vol Kap: fmat inv mul
-- statement:
--   The Loc Vol Kap construction uses the fmat inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolKap.lean#L159-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolKap.lean#L159-L160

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

theorem Formalism.L2.SG.LocVolKap.fmat_inv_mul (x : I.Gf) : I.fmat x⁻¹ * I.fmat x = 1 := by sorry

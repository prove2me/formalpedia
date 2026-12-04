-- Prove2me | Theorems.hex_52.hex_40.Thm_Formalism_L2_SG_Pf_AlTie_natCast_mem_plEquiv
-- name    : Formalism.L2.SG.Pf.AlTie.natCast_mem_plEquiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:17:35.420369+00:00
-- url     : https://prove2.me/theorems/5240ee50-2df6-5cf6-a690-bb78116ff5b2
-- title:
--   Al Tie: nat Cast mem pl Equiv
-- statement:
--   The Al Tie construction uses the nat Cast mem pl Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/AlTiePl.lean#L342-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/AlTiePl.lean#L342-L343

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_a6.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_AFTransport
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTiePl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTie
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.Pf.AlTie.natCast_mem_plEquiv (v : HeightOneSpectrum (𝓞 X.B.I.F)) (n : ℕ) :
    ((n : 𝓞 D.host.F) ∈ (plEquiv X v).asIdeal) ↔ ((n : 𝓞 X.B.I.F) ∈ v.asIdeal) := by sorry

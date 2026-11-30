-- Prove2me | Theorems.hex_d1.hex_01.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_iv_OF
-- name    : Formalism.L2.SG.Pf.LatDictZ.Z5.iv_OF
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T14:26:08.287802+00:00
-- url     : https://prove2.me/theorems/d1018300-0da2-4636-ad21-a750b77adde2
-- title:
--   Z5: iv OF
-- statement:
--   The Z5 construction uses the iv OF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LatDictZGlueA.lean#L247-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LatDictZGlueA.lean#L247-L252

import Mathlib
import Definitions.hex_30.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZSt
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_61.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZGlueA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LatDictZ Formalism.L2.SG.Pf.LatDictZ.Z5
open Formalism.MainNotions.S PIW.AdelClassFin Formalism.L2.SG.Pf.LatDictZ
variable (I : AutInst)

theorem Formalism.L2.SG.Pf.LatDictZ.Z5.iv_OF (a : 𝓞 I.F) (w : Fin I.n → I.E) :
    iv I (algebraMap (𝓞 I.F) (𝓞 I.E) a • w) = iA I (algebraMap (𝓞 I.F) (Af I.F) a) • iv I w := by sorry

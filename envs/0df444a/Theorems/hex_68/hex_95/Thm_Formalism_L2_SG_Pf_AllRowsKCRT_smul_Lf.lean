-- Prove2me | Theorems.hex_68.hex_95.Thm_Formalism_L2_SG_Pf_AllRowsKCRT_smul_Lf
-- name    : Formalism.L2.SG.Pf.AllRowsKCRT.smul_Lf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:04:33.267016+00:00
-- url     : https://prove2.me/theorems/689507b9-12af-556c-8734-942ff523865f
-- title:
--   All Rows KCRT: smul Lf
-- statement:
--   The All Rows KCRT construction uses the smul Lf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsKCRT.lean#L141-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsKCRT.lean#L141-L143

import Mathlib
import Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
import Definitions.hex_61.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZGlueA
import Definitions.hex_54.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKCRT
import Theorems.hex_90.hex_ce.Thm_Formalism_L2_SG_Pf_BunEx_Unip_smul_Lf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsKCRT
open NumberField Matrix IsDedekindDomain Formalism.MainNotions.S Formalism.L2.SG.Pf.unitaryCongruence
open scoped TensorProduct
variable (I : AutInst)
open LatDictZ.Z5

theorem Formalism.L2.SG.Pf.AllRowsKCRT.smul_Lf {u : I.E ⊗[I.F] Af I.F} (hI : u ∈ IntAf I.F I.E) {y : Fin I.n → I.E ⊗[I.F] Af I.F}
    (hy : y ∈ I.Lf) : u • y ∈ I.Lf := by sorry

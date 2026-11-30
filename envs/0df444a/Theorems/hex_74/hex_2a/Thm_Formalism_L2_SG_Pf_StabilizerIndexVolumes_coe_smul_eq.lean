-- Prove2me | Theorems.hex_74.hex_2a.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_coe_smul_eq
-- name    : Formalism.L2.SG.Pf.StabilizerIndexVolumes.coe_smul_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:57:21.964051+00:00
-- url     : https://prove2.me/theorems/742a5fe5-11bf-5933-b173-74a7212220f4
-- title:
--   Stabilizer Index Volumes: coe smul eq
-- statement:
--   The Stabilizer Index Volumes construction uses the coe smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/NatSmulMem.lean#L92-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/NatSmulMem.lean#L92-L92

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_bf.hex_16.Def_Lemmata_GeneralBFactThirdVersion_Imports
import Definitions.hex_16.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_NatSmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E] {V : Type} [AddCommGroup V] [Module E V] [Module (𝓞 E) V]
  [IsScalarTower (𝓞 E) E V]

theorem Formalism.L2.SG.Pf.StabilizerIndexVolumes.coe_smul_eq (o : 𝓞 E) (v : V) : (o : E) • v = o • v := by sorry

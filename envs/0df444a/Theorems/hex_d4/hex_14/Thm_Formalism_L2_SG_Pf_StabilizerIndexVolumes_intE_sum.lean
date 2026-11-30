-- Prove2me | Theorems.hex_d4.hex_14.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_intE_sum
-- name    : Formalism.L2.SG.Pf.StabilizerIndexVolumes.intE_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:57:17.524134+00:00
-- url     : https://prove2.me/theorems/d4145cbf-51bd-50d8-995a-7fb68e182eb3
-- title:
--   Stabilizer Index Volumes: int E sum
-- statement:
--   The Stabilizer Index Volumes construction uses the int E sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/NatSmulMem.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/NatSmulMem.lean#L39-L45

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
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.SG.Pf.StabilizerIndexVolumes.intE_sum {ι : Type*} (s : Finset ι) (x : ι → E) (h : ∀ i ∈ s, IntE (x i)) : IntE (∑ i ∈ s, x i) := by sorry

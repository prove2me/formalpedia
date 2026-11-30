-- Prove2me | Theorems.hex_81.hex_a6.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_den_fin
-- name    : Formalism.L2.SG.Pf.StabilizerIndexVolumes.den_fin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:57:24.439484+00:00
-- url     : https://prove2.me/theorems/81a60a32-ca35-5373-848b-43dbb029e67c
-- title:
--   Stabilizer Index Volumes: den fin
-- statement:
--   The Stabilizer Index Volumes construction uses the den fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/NatSmulMem.lean#L57-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/NatSmulMem.lean#L57-L65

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

theorem Formalism.L2.SG.Pf.StabilizerIndexVolumes.den_fin {ι : Type*} [Fintype ι] (x : ι → E) : ∃ m : ℕ, m ≠ 0 ∧ ∀ i, IntE ((m : E) * x i) := by sorry

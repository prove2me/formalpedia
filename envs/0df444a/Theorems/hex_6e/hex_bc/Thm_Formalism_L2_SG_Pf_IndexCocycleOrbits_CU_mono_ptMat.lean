-- Prove2me | Theorems.hex_6e.hex_bc.Thm_Formalism_L2_SG_Pf_IndexCocycleOrbits_CU_mono_ptMat
-- name    : Formalism.L2.SG.Pf.IndexCocycleOrbits.CU.mono_ptMat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:17:13.754134+00:00
-- url     : https://prove2.me/theorems/6ebc840f-41f9-5ee4-9dff-fa2cb527c34f
-- title:
--   CU: mono pt Mat
-- statement:
--   The CU construction uses the mono pt Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IndexCocycleOrbits/PtEntryExists.lean#L56-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IndexCocycleOrbits/PtEntryExists.lean#L56-L66

import Mathlib
import Definitions.hex_38.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_OrbStabZ
import Definitions.hex_c4.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_PtEntryExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IndexCocycleOrbits Formalism.L2.SG.Pf.IndexCocycleOrbits.CU
open Formalism.MainNotions.S Matrix

theorem Formalism.L2.SG.Pf.IndexCocycleOrbits.CU.mono_ptMat {K : Type*} [Zero K] {N : ℕ} (p : Point K N) : Mono (ptMat p) := by sorry

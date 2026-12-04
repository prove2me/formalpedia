-- Prove2me | Theorems.hex_d8.hex_08.Thm_Formalism_L2_SG_Pf_IndexCocycleOrbits_CU_ptEntry_lt
-- name    : Formalism.L2.SG.Pf.IndexCocycleOrbits.CU.ptEntry_lt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:47:51.138042+00:00
-- url     : https://prove2.me/theorems/d808282b-4448-55ad-ac7e-3d1348c23d34
-- title:
--   CU: pt Entry lt
-- statement:
--   The CU construction uses the pt Entry lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IndexCocycleOrbits/PtEntryExists.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IndexCocycleOrbits/PtEntryExists.lean#L18-L24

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

theorem Formalism.L2.SG.Pf.IndexCocycleOrbits.CU.ptEntry_lt {K : Type*} [Zero K] :
    ∀ (bs : List (K × ℕ)) (i j : ℕ), ptEntry bs i j ≠ 0 → j < (bs.map Prod.snd).sum
  := by sorry

-- Prove2me | Theorems.hex_a4.hex_4b.Thm_Formalism_L2_SG_Pf_LocUnramB_int_of_orbL
-- name    : Formalism.L2.SG.Pf.LocUnramB.int_of_orbL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:37:21.12936+00:00
-- url     : https://prove2.me/theorems/a44b6eb9-0ce0-537e-8fc9-8de02f367f3e
-- title:
--   Loc Unram B: int of orb L
-- statement:
--   The Loc Unram B construction uses the int of orb L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocUnramB.lean#L252-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocUnramB.lean#L252-L264

import Mathlib
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_83.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBCut
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUnramB
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramB
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups MeasureTheory Formalism.L2.SG.Pf.AtPt
open Classical
variable {E : Type} [CommRing E] (R : Subring E) {m : ℕ}

theorem Formalism.L2.SG.Pf.LocUnramB.int_of_orbL {W L N : Matrix (Fin m) (Fin m) E} (H : Mono R W) (hL : IsLoU L)
    (hU : IsUpU (W * N * H.inv)) (hY : ∀ i j, (L * W * N) i j ∈ R) :
    (∀ i j, L i j ∈ R) ∧ ∀ i j, N i j ∈ R := by sorry

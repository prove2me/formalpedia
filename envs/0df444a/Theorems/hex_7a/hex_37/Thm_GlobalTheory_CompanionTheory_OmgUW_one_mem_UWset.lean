-- Prove2me | Theorems.hex_7a.hex_37.Thm_GlobalTheory_CompanionTheory_OmgUW_one_mem_UWset
-- name    : GlobalTheory.CompanionTheory.OmgUW.one_mem_UWset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:52:15.575489+00:00
-- url     : https://prove2.me/theorems/7a37b437-0323-5ae4-bc91-577567e767e0
-- title:
--   Omg UW: one mem UWset
-- statement:
--   The Omg UW construction uses the one mem UWset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/WeylGroupActions/OmgLeftRight.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/WeylGroupActions/OmgLeftRight.lean#L11-L13

import Mathlib
import Definitions.hex_43.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShiftAtRExistsEq
import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
import Definitions.hex_6c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OmgEquivariant
import Definitions.hex_9b.hex_e1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_OmgLeftRight
import Theorems.hex_0e.hex_db.Thm_Formalism_FourierDecayAlt_P_PBO_one_mem_UWset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OmgUW

theorem GlobalTheory.CompanionTheory.OmgUW.one_mem_UWset (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) :
    (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) ∈ UWset k r z := by sorry

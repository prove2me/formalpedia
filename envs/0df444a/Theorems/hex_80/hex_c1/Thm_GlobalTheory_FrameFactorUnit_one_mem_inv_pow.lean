-- Prove2me | Theorems.hex_80.hex_c1.Thm_GlobalTheory_FrameFactorUnit_one_mem_inv_pow
-- name    : GlobalTheory.FrameFactorUnit.one_mem_inv_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:55:45.184664+00:00
-- url     : https://prove2.me/theorems/80c1388c-aaba-5843-8316-4fe55c76b15d
-- title:
--   Frame Factor Unit: one mem inv pow
-- statement:
--   The Frame Factor Unit construction uses the one mem inv pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameFactorsLocalUnitsAlmostAll.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameFactorsLocalUnitsAlmostAll.lean#L24-L34

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_4c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameFactorsLocalUnitsAlmostAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.FrameFactorUnit
open Formalism.MainNotions.S.LocNG IsDedekindDomain
open scoped nonZeroDivisors
variable {D : D7}

theorem GlobalTheory.FrameFactorUnit.one_mem_inv_pow (k : ℕ) : (1 : D.host.E) ∈ (ddS D)⁻¹ ^ k := by sorry

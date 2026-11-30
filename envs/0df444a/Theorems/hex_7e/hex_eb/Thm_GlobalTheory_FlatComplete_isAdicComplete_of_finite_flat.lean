-- Prove2me | Theorems.hex_7e.hex_eb.Thm_GlobalTheory_FlatComplete_isAdicComplete_of_finite_flat
-- name    : GlobalTheory.FlatComplete.isAdicComplete_of_finite_flat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:08:31.118498+00:00
-- url     : https://prove2.me/theorems/7eebcb59-3b32-4628-83e8-5ba404424f70
-- title:
--   Flat Complete: is Adic Complete of finite flat
-- statement:
--   The Flat Complete construction uses the is Adic Complete of finite flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsAdicCompleteOfFiniteBasis.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsAdicCompleteOfFiniteBasis.lean#L48-L54

import Mathlib
import Definitions.hex_77.hex_11.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicColimitOfFactor
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfFiniteBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open GlobalTheory.AdicColimit
open GlobalTheory GlobalTheory.FlatComplete

theorem GlobalTheory.FlatComplete.isAdicComplete_of_finite_flat (O : Type) [CommRing O] [IsLocalRing O] (J : Ideal O)
    (hO : IsAdicComplete J O) (A : Type) [CommRing A] [Algebra O A] [Module.Finite O A]
    [Module.Flat O A] : IsAdicComplete (J.map (algebraMap O A)) A := by sorry

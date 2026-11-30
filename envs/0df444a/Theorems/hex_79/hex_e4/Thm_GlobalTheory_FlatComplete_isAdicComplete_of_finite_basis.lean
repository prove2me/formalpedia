-- Prove2me | Theorems.hex_79.hex_e4.Thm_GlobalTheory_FlatComplete_isAdicComplete_of_finite_basis
-- name    : GlobalTheory.FlatComplete.isAdicComplete_of_finite_basis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:35:56.387981+00:00
-- url     : https://prove2.me/theorems/79e48028-09c4-5f49-9b55-34b52f478e1d
-- title:
--   Flat Complete: is Adic Complete of finite basis
-- statement:
--   The Flat Complete construction uses the is Adic Complete of finite basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsAdicCompleteOfFiniteBasis.lean#L25-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsAdicCompleteOfFiniteBasis.lean#L25-L46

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

theorem GlobalTheory.FlatComplete.isAdicComplete_of_finite_basis {O M ι : Type} [CommRing O] [AddCommGroup M] [Module O M]
    [Fintype ι] (b : Module.Basis ι O M) (J : Ideal O) [hO : IsAdicComplete J O] :
    IsAdicComplete J M := by sorry

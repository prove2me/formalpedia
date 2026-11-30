-- Prove2me | Theorems.hex_b5.hex_e7.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TotPos_ne_zero_9b10a5fe2d3c
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TotPos_ne_zero_9b10a5fe2d3c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:10:47.311513+00:00
-- url     : https://prove2.me/theorems/b5e7de22-1cb3-5045-bfce-eb7d82a8013a
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Tot Pos ne zero 9b10a5fe2d3c: P2 M Global Theory Companion Theory Hypotheses  Shintani Tot Pos ne zero 9b10a5fe2d3c
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Tot Pos ne zero 9b10a5fe2d3c construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Tot Pos ne zero 9b10a5fe2d3c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L15-L20

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_3a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassConeParametrization
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TotPos_ne_zero_9b10a5fe2d3c [IsTotallyReal F] {x : F} (h : TotPos F x) : x ≠ 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«TotPos».«ne_zero» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TotPos_ne_zero_9b10a5fe2d3c

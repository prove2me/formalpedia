-- Prove2me | Theorems.hex_51.hex_56.Thm_P2M_GlobalTheory_CompanionTheory_BZPhiPG_DetPG_dpowM_zero__9f2fff427710
-- name    : P2M_GlobalTheory_CompanionTheory_BZPhiPG_DetPG_dpowM_zero__9f2fff427710
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:29:23.972142+00:00
-- url     : https://prove2.me/theorems/51568fc7-5726-5ee5-8331-f29110897c8e
-- title:
--   P2 M Global Theory Companion Theory BZPhi PG Det PG dpow M zero  9f2fff427710: P2 M Global Theory Companion Theory BZPhi PG Det PG dpow M zero  9f2fff427710
-- statement:
--   The P2 M Global Theory Companion Theory BZPhi PG Det PG dpow M zero  9f2fff427710 construction uses the P2 M Global Theory Companion Theory BZPhi PG Det PG dpow M zero  9f2fff427710 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusCharactersProductOne.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusCharactersProductOne.lean#L69-L71

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_f3.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusCharactersProductOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.DetPG
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_CompanionTheory_BZPhiPG_DetPG_dpowM_zero__9f2fff427710 (n : ℕ) : dpowM (k := k) n 0 = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«BZPhiPG».«DetPG».«dpowM_zero'» := P2M_GlobalTheory_CompanionTheory_BZPhiPG_DetPG_dpowM_zero__9f2fff427710

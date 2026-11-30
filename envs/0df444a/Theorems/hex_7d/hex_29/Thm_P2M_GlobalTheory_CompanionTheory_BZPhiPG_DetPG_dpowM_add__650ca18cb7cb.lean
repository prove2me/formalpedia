-- Prove2me | Theorems.hex_7d.hex_29.Thm_P2M_GlobalTheory_CompanionTheory_BZPhiPG_DetPG_dpowM_add__650ca18cb7cb
-- name    : P2M_GlobalTheory_CompanionTheory_BZPhiPG_DetPG_dpowM_add__650ca18cb7cb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:29:25.043321+00:00
-- url     : https://prove2.me/theorems/7d295484-c61c-5351-adee-7136d6750673
-- title:
--   P2 M Global Theory Companion Theory BZPhi PG Det PG dpow M add  650ca18cb7cb: P2 M Global Theory Companion Theory BZPhi PG Det PG dpow M add  650ca18cb7cb
-- statement:
--   The P2 M Global Theory Companion Theory BZPhi PG Det PG dpow M add  650ca18cb7cb construction uses the P2 M Global Theory Companion Theory BZPhi PG Det PG dpow M add  650ca18cb7cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusCharactersProductOne.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusCharactersProductOne.lean#L65-L67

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

theorem P2M_GlobalTheory_CompanionTheory_BZPhiPG_DetPG_dpowM_add__650ca18cb7cb (n : ℕ) (s t : ℝ) : dpowM (k := k) n (s + t) = dpowM n s * dpowM n t := by sorry

alias «GlobalTheory».«CompanionTheory».«BZPhiPG».«DetPG».«dpowM_add'» := P2M_GlobalTheory_CompanionTheory_BZPhiPG_DetPG_dpowM_add__650ca18cb7cb

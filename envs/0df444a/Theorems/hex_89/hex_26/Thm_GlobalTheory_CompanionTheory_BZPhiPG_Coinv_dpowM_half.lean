-- Prove2me | Theorems.hex_89.hex_26.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Coinv_dpowM_half
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.Coinv.dpowM_half
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:56:48.181403+00:00
-- url     : https://prove2.me/theorems/8926e70f-2864-4454-87e7-cdd5887622e7
-- title:
--   Coinv: dpow M half
-- statement:
--   The Coinv construction uses the dpow M half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedCoinvariantLeviAction.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedCoinvariantLeviAction.lean#L22-L31

import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_3e.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeFunctorTwistEquiv
import Definitions.hex_3a.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedCoinvariantLeviAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Coinv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZPhiPG.Coinv.dpowM_half (i : ℕ) (a : Mir k i) :
    ((dpowM i (1 / 2) a : ℂˣ) : ℂ) * ((dpowM i (-1 / 2) a : ℂˣ) : ℂ) = 1 := by sorry

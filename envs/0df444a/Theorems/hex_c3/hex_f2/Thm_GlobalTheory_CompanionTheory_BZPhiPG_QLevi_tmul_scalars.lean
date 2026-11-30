-- Prove2me | Theorems.hex_c3.hex_f2.Thm_GlobalTheory_CompanionTheory_BZPhiPG_QLevi_tmul_scalars
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.QLevi.tmul_scalars
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:18:33.286883+00:00
-- url     : https://prove2.me/theorems/c3f23e6e-a8ef-58fa-b040-eefc8b419db1
-- title:
--   QLevi: tmul scalars
-- statement:
--   The QLevi construction uses the tmul scalars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoinvariantLeviActionModulus.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoinvariantLeviActionModulus.lean#L13-L18

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_ca.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIso
import Definitions.hex_9f.hex_e1.Def_GroundTheory_PAdicHodge_FactorizationFactorialLe
import Definitions.hex_53.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoinvariantLeviActionModulus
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.QLevi

theorem GlobalTheory.CompanionTheory.BZPhiPG.QLevi.tmul_scalars {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] (x : A) (y : B)
    (c d d' e f : ℂ) (hd : d * d' = 1) :
    (c * (e * f)) • (x ⊗ₜ[ℂ] y) = (d * e) • ((c • d' • x) ⊗ₜ[ℂ] (f • y)) := by sorry

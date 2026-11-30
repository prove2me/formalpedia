-- Prove2me | Theorems.hex_8f.hex_22.Thm_GlobalTheory_CompanionTheory_LeibOrd_GLZero_nonempty_prodPG_zero
-- name    : GlobalTheory.CompanionTheory.LeibOrd.GLZero.nonempty_prodPG_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:17:09.173279+00:00
-- url     : https://prove2.me/theorems/8f223459-50c3-5931-a38a-a0bb963e3e9f
-- title:
--   GLZero: nonempty prod PG zero
-- statement:
--   The GLZero construction uses the nonempty prod PG zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiProductLeftRankZero.lean#L176-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiProductLeftRankZero.lean#L176-L184

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_ee.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPreservesIsomorphism
import Definitions.hex_e9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductLeftRankZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.CompanionTheory.LeibOrd.GLZero
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.LeibOrd.GLZero.nonempty_prodPG_zero {i : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (Mir k i) V) (σ : Representation ℂ (GL (Fin 0) k) W) (hρ : IsSmooth ρ) :
    Nonempty ((prodPG ρ σ).Equiv (trT (G := Mir k (i + 0)) ρ W)) := by sorry

-- Prove2me | Theorems.hex_be.hex_73.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_Fr_gram_P
-- name    : GlobalTheory.CompanionTheory.RedCov.Levi.Fr.gram_P
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:29:47.26676+00:00
-- url     : https://prove2.me/theorems/be73a3d1-4863-5d48-9a7e-c2182ab16a04
-- title:
--   Fr: gram P
-- statement:
--   The Fr construction uses the gram P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L440-L442
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L440-L442

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRank
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Matrix
open Formalism.UG (cT cT_mul cT_one UJ bc)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Levi
open NumberField GlobalTheory.SiegelSet Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n m r : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {J' : Matrix (Fin m) (Fin m) E} {P : Matrix (Fin n) (Fin m) E}
  {Q : Matrix (Fin m) (Fin n) E} {X Y : Matrix (Fin n) (Fin (r + 1)) E}
variable (h : Fr (σ : E →+* E) J J' P Q (hd X) (hd Y)) (hW : IsWittFrame σ J X Y)
include h hW

theorem GlobalTheory.CompanionTheory.RedCov.Levi.Fr.gram_P {a b : ℕ} (U : Matrix (Fin m) (Fin a) E) (V : Matrix (Fin m) (Fin b) E) :
    cT (σ : E →+* E) U * J' * V = cT (σ : E →+* E) (P * U) * J * (P * V) := by sorry

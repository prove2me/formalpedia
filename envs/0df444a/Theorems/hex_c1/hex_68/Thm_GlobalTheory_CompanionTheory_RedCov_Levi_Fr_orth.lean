-- Prove2me | Theorems.hex_c1.hex_68.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_Fr_orth
-- name    : GlobalTheory.CompanionTheory.RedCov.Levi.Fr.orth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:30:28.210045+00:00
-- url     : https://prove2.me/theorems/c16813ea-507d-544e-91b6-626d86c649cd
-- title:
--   Fr: orth
-- statement:
--   The Fr construction uses the orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L418-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L418-L424

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRank
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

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

theorem GlobalTheory.CompanionTheory.RedCov.Levi.Fr.orth : cT (σ : E →+* E) (hd X) * J * tl X = 0 ∧ cT (σ : E →+* E) (hd X) * J * tl Y = 0 ∧
    cT (σ : E →+* E) (hd Y) * J * tl X = 0 ∧ cT (σ : E →+* E) (hd Y) * J * tl Y = 0 := by sorry

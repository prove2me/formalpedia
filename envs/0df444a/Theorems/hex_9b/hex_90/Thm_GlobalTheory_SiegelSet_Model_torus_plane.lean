-- Prove2me | Theorems.hex_9b.hex_90.Thm_GlobalTheory_SiegelSet_Model_torus_plane
-- name    : GlobalTheory.SiegelSet.Model.torus_plane
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:20:45.176466+00:00
-- url     : https://prove2.me/theorems/9b909ad7-77a8-5bfd-a260-a9de7fb582de
-- title:
--   Model: torus plane
-- statement:
--   The Model construction uses the torus plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsCuspidalNeZero.lean#L137-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsCuspidalNeZero.lean#L137-L146

import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_b2.hex_67.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCuspidalNeZero_8aff89994d7c1409
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal Pointwise
open GlobalTheory GlobalTheory.SiegelSet GlobalTheory.SiegelSet.Model
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}

theorem GlobalTheory.SiegelSet.Model.torus_plane {t : Fin 1 → ℝ} {a : GAd σ (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) E)}
    (ha : IsTorusElt σ _ (!![1; 0] : Matrix (Fin 2) (Fin 1) E) !![0; 1] t a) (w : InfinitePlace F) (τ : EmbOver E w) :
    archMat σ _ τ (projArch σ _ w a) = !![(t 0 : ℂ), 0; 0, (t 0 : ℂ)⁻¹] := by sorry

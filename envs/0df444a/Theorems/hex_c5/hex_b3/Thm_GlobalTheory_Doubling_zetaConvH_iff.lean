-- Prove2me | Theorems.hex_c5.hex_b3.Thm_GlobalTheory_Doubling_zetaConvH_iff
-- name    : GlobalTheory.Doubling.zetaConvH_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:07:00.863831+00:00
-- url     : https://prove2.me/theorems/c5b398c4-837e-50da-b505-525f6a7fd43d
-- title:
--   Doubling: zeta Conv H iff
-- statement:
--   The Doubling construction uses the zeta Conv H iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/T2SpaceAdeleRing.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/T2SpaceAdeleRing.lean#L54-L56

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (ν : (R ⊗[F] E)ˣ →* ℝ≥0)
  (K : Subgroup (HA R σ Q))
variable {Q}
variable {σ ν K}
variable [TopologicalSpace R]

theorem GlobalTheory.Doubling.zetaConvH_iff (h : Q = dblGram finSumFinEquiv J) (m : Measure (HA R σ J)) (Φ : HA R σ Q → ℂ)
    (c : HA R σ J → ℂ) :
    ZetaConvH σ h m Φ c ↔ Integrable (fun g => Φ (ioH R σ h (g, 1)) * starRingEnd ℂ (c g)) m := by sorry

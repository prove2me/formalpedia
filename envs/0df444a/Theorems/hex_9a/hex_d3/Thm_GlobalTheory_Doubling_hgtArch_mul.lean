-- Prove2me | Theorems.hex_9a.hex_d3.Thm_GlobalTheory_Doubling_hgtArch_mul
-- name    : GlobalTheory.Doubling.hgtArch_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:07:12.370182+00:00
-- url     : https://prove2.me/theorems/9ad3861f-90cd-5e41-ba7c-6b03dcb11a3e
-- title:
--   Doubling: hgt Arch mul
-- statement:
--   The Doubling construction uses the hgt Arch mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/T2SpaceAdeleRing.lean#L214-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/T2SpaceAdeleRing.lean#L214-L216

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (L : Submodule (𝓞 E) (Fin n → E))
variable {σ Q L} {a : GL (Fin n) (AF F ⊗[F] E)}

theorem GlobalTheory.Doubling.hgtArch_mul (hc : IsCMExt F E σ) {w : InfinitePlace F} {b : GL (Fin n) (w.Completion ⊗[F] E)}
    (p : siegelH w.Completion σ Q) {k : GArch σ Q w} (hk : k ∈ KArch σ Q w b) :
    hgtArch σ Q w b (p * k) = absEw F E w (aH _ σ Q p) := by sorry

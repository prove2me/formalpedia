-- Prove2me | Theorems.hex_75.hex_5d.Thm_GlobalTheory_Doubling_isOpen_KFin
-- name    : GlobalTheory.Doubling.isOpen_KFin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:14:48.318511+00:00
-- url     : https://prove2.me/theorems/755df99e-8d60-594e-a189-26f9d069864f
-- title:
--   Doubling: is Open KFin
-- statement:
--   The Doubling construction uses the is Open KFin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/T2SpaceAdeleRing.lean#L223-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/T2SpaceAdeleRing.lean#L223-L223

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
variable [Submodule.IsLattice E L]

theorem GlobalTheory.Doubling.isOpen_KFin (v : HeightOneSpectrum (𝓞 F)) : IsOpen (KFin σ Q L v : Set (GLoc σ Q v)) := by sorry

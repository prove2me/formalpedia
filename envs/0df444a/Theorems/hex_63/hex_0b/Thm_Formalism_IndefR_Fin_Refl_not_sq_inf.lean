-- Prove2me | Theorems.hex_63.hex_0b.Thm_Formalism_IndefR_Fin_Refl_not_sq_inf
-- name    : Formalism.IndefR.Fin.Refl.not_sq_inf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:33:49.722772+00:00
-- url     : https://prove2.me/theorems/630b4d5f-2c1a-539f-b5e9-1162532a96c5
-- title:
--   Refl: not sq inf
-- statement:
--   The Refl construction uses the not sq inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/UniqPlugPl.lean#L203-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/UniqPlugPl.lean#L203-L221

import Definitions.hex_1b.hex_10.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SecondCharacterFact
import Definitions.hex_6f.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_UniqPlugPl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
  IsDedekindDomain NumberField Topology Filter Formalism.IndefR.Fin.U1
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.Refl
variable {F : Type} [Field F] [NumberField F]

theorem Formalism.IndefR.Fin.Refl.not_sq_inf {E : Type} [Field E] [NumberField E] [Algebra F E] [IsTotallyReal F] (δ : E) (hδ0 : δ ≠ 0)
    (hδ : ∀ φ : E →+* ℂ, starRingEnd ℂ (φ δ) = -φ δ) (Δ : F) (hΔ : algebraMap F E Δ = δ * δ)
    (w : InfinitePlace F) (s : w.Completion) : s * s ≠ algebraMap F w.Completion Δ := by sorry

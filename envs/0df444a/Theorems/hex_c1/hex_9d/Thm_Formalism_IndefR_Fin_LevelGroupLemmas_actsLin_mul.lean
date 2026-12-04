-- Prove2me | Theorems.hex_c1.hex_9d.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_actsLin_mul
-- name    : Formalism.IndefR.Fin.LevelGroupLemmas.actsLin_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:33:29.946595+00:00
-- url     : https://prove2.me/theorems/c19d22cc-2c95-54be-88b6-0e795cd6ff45
-- title:
--   Level Group Lemmas: acts Lin mul
-- statement:
--   The Level Group Lemmas construction uses the acts Lin mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ActsLinOfSplitLin.lean#L97-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ActsLinOfSplitLin.lean#L97-L102

import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Fin.LevelGroupLemmas.actsLin_mul {S T : HSp D} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
    {Tm : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)} {e : AE D} {Λ : AddSubgroup (WO S T)} {p q : GA D S × GA D T} {c d : ℂ}
    (hp : ActsLin om Tm e Λ p c) (hq : ActsLin om Tm e Λ q d)
    (hsb : ∀ Φ, IsSBHalf e Λ Φ → IsSBHalf e Λ (actPull q Φ)) : ActsLin om Tm e Λ (p * q) (c * d) := by sorry

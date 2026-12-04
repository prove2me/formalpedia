-- Prove2me | Theorems.hex_c8.hex_ff.Thm_Formalism_IndefR_Eqv_natCast_kP_eq_zero_of_mem
-- name    : Formalism.IndefR.Eqv.natCast_kP_eq_zero_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:14:23.663892+00:00
-- url     : https://prove2.me/theorems/c8ff8691-ed0c-5d5a-8f4b-285c6318fb72
-- title:
--   Eqv: nat Cast k P eq zero of mem
-- statement:
--   The Eqv construction uses the nat Cast k P eq zero of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/NatCastKPZero.lean#L219-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/NatCastKPZero.lean#L219-L222

import Definitions.hex_86.hex_03.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelA
import Definitions.hex_ae.hex_f3.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelASt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NatCastKPZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Matrix
open scoped TensorProduct Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
variable {β : GL (Fin V.rank) (Lev.EAf D)} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {N : ℕ}

theorem Formalism.IndefR.Eqv.natCast_kP_eq_zero_of_mem (PP : Formalism.L2.DIV.Pl D.host.E) (M : ℕ) (hP : ((M : 𝓞 D.host.E)) ∈ PP.asIdeal) :
    (M : Formalism.L2.DIV.kP PP) = 0 := by sorry

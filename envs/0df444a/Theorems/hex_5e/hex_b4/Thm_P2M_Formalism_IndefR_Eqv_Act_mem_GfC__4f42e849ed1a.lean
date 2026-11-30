-- Prove2me | Theorems.hex_5e.hex_b4.Thm_P2M_Formalism_IndefR_Eqv_Act_mem_GfC__4f42e849ed1a
-- name    : P2M_Formalism_IndefR_Eqv_Act_mem_GfC__4f42e849ed1a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:00:00.99605+00:00
-- url     : https://prove2.me/theorems/5eb49c41-3931-50de-b768-4f48e9ae9db0
-- title:
--   P2 M Formalism Indef R Eqv Act mem Gf C  4f42e849ed1a: P2 M Formalism Indef R Eqv Act mem Gf C  4f42e849ed1a
-- statement:
--   The P2 M Formalism Indef R Eqv Act mem Gf C  4f42e849ed1a construction uses the P2 M Formalism Indef R Eqv Act mem Gf C  4f42e849ed1a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/GEqBase.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/GEqBase.lean#L17-L19

import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_67.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.Act
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}

theorem P2M_Formalism_IndefR_Eqv_Act_mem_GfC__4f42e849ed1a (h : GA D V) : h ∈ GfC V ↔ (matA D V h).map (infPart D) = 1 := by sorry

alias «Formalism».«IndefR».«Eqv».«Act».«mem_GfC'» := P2M_Formalism_IndefR_Eqv_Act_mem_GfC__4f42e849ed1a

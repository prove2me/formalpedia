-- Prove2me | Theorems.hex_76.hex_21.Thm_Formalism_IndefR_Eqv_ent_eq
-- name    : Formalism.IndefR.Eqv.ent_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:15:03.403617+00:00
-- url     : https://prove2.me/theorems/7621464b-9496-51fb-8bd7-b1999f8f63e0
-- title:
--   Eqv: ent eq
-- statement:
--   The Eqv construction uses the ent eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/NatCastKPZero.lean#L203-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/NatCastKPZero.lean#L203-L217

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

theorem Formalism.IndefR.Eqv.ent_eq (hF : Formalism.L2.DIV.IsFrame β Λ) (g : GL (Fin V.rank) (Lev.EAf D)) (hg : Stabs Λ g) (hgi : Stabs Λ g⁻¹)
    (M : ℕ) (j : Fin V.rank) (z : Fin V.rank → Lev.EAf D)
    (hgz : (g.val - 1) *ᵥ (fun i => β.val i j) = (M : Lev.EAf D) • z) (i : Fin V.rank)
    (hs : ((β⁻¹).val *ᵥ z) i ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) :
    (yOf hF g hg hgi).val i j = (1 : Matrix (Fin V.rank) (Fin V.rank) (Formalism.L2.Herm.intAf D.host.F D.host.E)) i j +
      (M : Formalism.L2.Herm.intAf D.host.F D.host.E) * ⟨_, hs⟩ := by sorry

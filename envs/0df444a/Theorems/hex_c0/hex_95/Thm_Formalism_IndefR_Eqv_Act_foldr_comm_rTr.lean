-- Prove2me | Theorems.hex_c0.hex_95.Thm_Formalism_IndefR_Eqv_Act_foldr_comm_rTr
-- name    : Formalism.IndefR.Eqv.Act.foldr_comm_rTr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:20:24.565714+00:00
-- url     : https://prove2.me/theorems/c0952506-d20c-5cd1-93e0-f2f3ed51e302
-- title:
--   Act: foldr comm r Tr
-- statement:
--   The Act construction uses the foldr comm r Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/GEqBase.lean#L87-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/GEqBase.lean#L87-L95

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
variable {D : D7} {V : HSp D} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) {κ : GA D V}

theorem Formalism.IndefR.Eqv.Act.foldr_comm_rTr (l : List ((GA D V → ℂ) → (GA D V → ℂ)))
    (h : ∀ f ∈ l, ∀ φ, f (rTr V κ φ) = rTr V κ (f φ)) (φ : GA D V → ℂ) :
    l.foldr (fun f acc => f acc) (rTr V κ φ) = rTr V κ (l.foldr (fun f acc => f acc) φ) := by sorry

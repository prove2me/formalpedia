-- Prove2me | Theorems.hex_d0.hex_e1.Thm_Formalism_L2_JoinChr_plOf_eq
-- name    : Formalism.L2.JoinChr.plOf_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:31:02.873697+00:00
-- url     : https://prove2.me/theorems/d0e1294e-7a64-49cc-8163-a6d037104e84
-- title:
--   Join Chr: pl Of eq
-- statement:
--   The Join Chr construction uses the pl Of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/JointCharacters/TauEEqEmbTau.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/JointCharacters/TauEEqEmbTau.lean#L14-L24

import Definitions.hex_c0.hex_85.Def_Formalism_LocalToGlobal_JointCharacters_SameChr
import Definitions.hex_52.hex_e7.Def_Formalism_LocalToGlobal_JointCharacters_TauEEqEmbTau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField ReciprocityTheory.Neutral.Bridge.HCFR
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.JoinChr
open Formalism.L2.Theta Formalism.L2.Host
variable {D : D7} {X : ThetaX D} {C : CharFrame D} {nch : NChoice D} {Tp : TupTied D C nch}

theorem Formalism.L2.JoinChr.plOf_eq {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} (hθ : IsInfFam (D := D) θ) (τ : D.what₂.Tau) :
    plOf D θ τ = InfinitePlace.mk (embTau D τ) := by sorry

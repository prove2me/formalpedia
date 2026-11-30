-- Prove2me | Theorems.hex_b1.hex_9b.Thm_Formalism_IndefR_RecTie_hilbTie_top
-- name    : Formalism.IndefR.RecTie.hilbTie_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:28:45.910226+00:00
-- url     : https://prove2.me/theorems/b19b44c3-f49e-5b97-b6d5-610006264ba9
-- title:
--   Rec Tie: hilb Tie top
-- statement:
--   The Rec Tie construction uses the hilb Tie top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RecTie.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RecTie.lean#L33-L34

import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_bc.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_GramCEqTranspose
import Definitions.hex_91.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_RecTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix IsDedekindDomain NumberField
open Formalism.L2.Theta
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.RecTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {N : Type*} [AddCommGroup N] [Module ℂ N]

theorem Formalism.IndefR.RecTie.hilbTie_top : HilbTie (⊤ : Submodule ℂ X) (fun a b => ⟪a, b⟫_ℂ) (Submodule.topEquiv.symm) := by sorry

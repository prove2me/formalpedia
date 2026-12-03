-- Prove2me | Theorems.hex_6e.hex_4e.Thm_Formalism_IndefR_AutomorphicEvaluation_eqCont_of_mem
-- name    : Formalism.IndefR.AutomorphicEvaluation.eqCont_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:26:45.100378+00:00
-- url     : https://prove2.me/theorems/6e4e93a4-f040-5188-9cba-03dd01296246
-- title:
--   Automorphic Evaluation: eq Cont of mem
-- statement:
--   The Automorphic Evaluation construction uses the eq Cont of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EqZeroOfVec.lean#L34-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EqZeroOfVec.lean#L34-L54

import Definitions.hex_e9.hex_8d.Def_Formalism_LocalToGlobal_IndefiniteReal_AutomorphicEvaluation
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_51.hex_d3.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.SchurOrthogonalityAlt
open scoped TensorProduct ContDiff InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.AutomorphicEvaluation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
variable {θ}
open Classical

theorem Formalism.IndefR.AutomorphicEvaluation.eqCont_of_mem {M : DSModel V S} {J : Set (GA D V)} {χ : GA D V → ℂ} {T : MMap M}
    (hT : T ∈ Mult θ M J χ) : EqCont θ M T := by sorry

-- Prove2me | Theorems.hex_52.hex_d6.Thm_GlobalTheory_SWLagSame_keeps_map_iff
-- name    : GlobalTheory.SWLagSame.keeps_map_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T22:13:13.506543+00:00
-- url     : https://prove2.me/theorems/52d60c82-2466-560b-8edb-e6b84c121807
-- title:
--   SWLag Same: keeps map iff
-- statement:
--   The SWLag Same construction uses the keeps map iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DoubledLagrangianEqIffSiegelParabolicCoset.lean#L177-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DoubledLagrangianEqIffSiegelParabolicCoset.lean#L177-L180

import Mathlib
import Definitions.hex_b3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameOfFst
import Definitions.hex_e8.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DoubledLagrangianEqIffSiegelParabolicCoset
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open GlobalTheory.RawLift GlobalTheory.SWLagTerms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SWLagSame
open GlobalTheory.RawLift GlobalTheory.SWLagTerms GlobalTheory.Doubling
variable {D : D7}

theorem GlobalTheory.SWLagSame.keeps_map_iff {K A : Type} [CommRing K] [CommRing A] (f : K →+* A) (hf : Function.Injective f) {n ι : Type}
    (e : n ⊕ n ≃ ι) (M : Matrix ι ι K) : KeepsDiag e (M.map f) ↔ KeepsDiag e M := by sorry

-- Prove2me | Theorems.hex_a5.hex_80.Thm_GlobalTheory_AutFunCounterexample_tens_inj
-- name    : GlobalTheory.AutFunCounterexample.tens_inj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:58:26.815503+00:00
-- url     : https://prove2.me/theorems/a580fa79-4e63-5d15-b5c6-bd4bc6b91dd7
-- title:
--   Aut Fun Counterexample: tens inj
-- statement:
--   The Aut Fun Counterexample construction uses the tens inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/EmbRelExistsUnique.lean#L72-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/EmbRelExistsUnique.lean#L72-L98

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AutFunCounterexample
open Matrix Formalism.UG
variable {D : D7}

theorem GlobalTheory.AutFunCounterexample.tens_inj {F E A B : Type} [Field F] [Field E] [Algebra F E] [CommRing A] [CommRing B] [Algebra F A]
    [Algebra F B] {n : ℕ} (m : Matrix (Fin n) (Fin n) ((A × B) ⊗[F] E))
    (a : m.map (Algebra.TensorProduct.map (AlgHom.fst F A B) (AlgHom.id F E)) = 1)
    (b : m.map (Algebra.TensorProduct.map (AlgHom.snd F A B) (AlgHom.id F E)) = 1) : m = 1 := by sorry

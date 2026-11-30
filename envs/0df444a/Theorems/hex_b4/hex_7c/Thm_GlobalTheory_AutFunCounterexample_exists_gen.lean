-- Prove2me | Theorems.hex_b4.hex_7c.Thm_GlobalTheory_AutFunCounterexample_exists_gen
-- name    : GlobalTheory.AutFunCounterexample.exists_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:48:10.364717+00:00
-- url     : https://prove2.me/theorems/b47c5d34-6849-4c10-855b-23aca63177c2
-- title:
--   Aut Fun Counterexample: exists gen
-- statement:
--   The Aut Fun Counterexample construction uses the exists gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/EmbRelExistsUnique.lean#L188-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/EmbRelExistsUnique.lean#L188-L221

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

theorem GlobalTheory.AutFunCounterexample.exists_gen {F E R : Type} [Field F] [Field E] [Algebra F E] [CommRing R] [Algebra F R] (σ : E →ₐ[F] E)
    {n r : ℕ} (J : Matrix (Fin n) (Fin n) E) (G : Matrix (Fin r) (Fin r) E) (P : Matrix (Fin n) (Fin r) E)
    (Gi : Matrix (Fin r) (Fin r) E) (hGi : G * Gi = 1) (hGi' : Gi * G = 1)
    (hG : cT (σ : E →+* E) P * J * P = G) (hJ : cT (σ : E →+* E) J = J) (hGh : cT (σ : E →+* E) G = G)
    (hP : cT (σ : E →+* E) (cT (σ : E →+* E) P) = P) (h : HR R σ G) :
    ∃ g : HR R σ J, g.1.1 * P.map (inclR (F := F) R) = P.map (inclR (F := F) R) * h.1.1 ∧
      ∀ x : Fin n → E, (cT (σ : E →+* E) P * J).mulVec x = 0 →
        g.1.1.mulVec (fun i => inclR (F := F) R (x i)) = fun i => inclR (F := F) R (x i) := by sorry

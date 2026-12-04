-- Prove2me | Theorems.hex_6b.hex_e5.Thm_Formalism_IndefR_Fin_integrableOn_mul_comp
-- name    : Formalism.IndefR.Fin.integrableOn_mul_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:27:36.59441+00:00
-- url     : https://prove2.me/theorems/6be572f9-d985-5720-90ce-c414001cbed8
-- title:
--   Fin: integrable On mul comp
-- statement:
--   The Fin construction uses the integrable On mul comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/CharCompl.lean#L131-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/CharCompl.lean#L131-L136

import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
import Definitions.hex_f4.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharCompl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Matrix Topology
open scoped TensorProduct ComplexConjugate Pointwise
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} (S T : HSp D)

theorem Formalism.IndefR.Fin.integrableOn_mul_comp (hψ : IsStdChar D ψ (-1)) {φ : MO S T → ℂ} (hφc : Continuous φ)
    (hφp : ∀ a z, φ (ratW T S a + z) = φ z) (g : C(QO S T, ℂ)) (μ : Measure (MO S T)) (𝓕 : Set (MO S T))
    (hμ : μ.IsAddHaarMeasure) (h𝓕 : IsAddFundamentalDomain (ratL T S) 𝓕 μ) :
    IntegrableOn (fun z => φ z * g (z : QO S T)) 𝓕 μ := by sorry

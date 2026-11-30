-- Prove2me | Theorems.hex_58.hex_0e.Thm_Formalism_L2_SG_Pf_redExists_holds
-- name    : Formalism.L2.SG.Pf.redExists_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:57:27.951209+00:00
-- url     : https://prove2.me/theorems/580e99b2-204b-5b8f-bbca-8a86de24b52d
-- title:
--   Pf: red Exists holds
-- statement:
--   The Pf construction uses the red Exists holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/TypedLoc.lean#L774-L790
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/TypedLoc.lean#L774-L790

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_d8.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLoc
import Definitions.hex_1a.hex_ac.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ModuliIntegralCharts
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open TypedLoc Formalism.MainNotions.S
open Formalism.MainNotions.S NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.BasicNotions Formalism.L2.SG.HidaSetting TypedLoc
open scoped TensorProduct
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem Formalism.L2.SG.Pf.redExists_holds : ∀ v : HeightOneSpectrum (𝓞 X.B.I.F), ((X.B.g : ℕ) : 𝓞 X.B.I.F) ∈ v.asIdeal →
    ∃ r : X.B.I.E ⊗[X.B.I.F] v.adicCompletion X.B.I.F →+* v.adicCompletion X.B.I.F,
      r (Formalism.UG.prV (E := X.B.I.E) v X.ew) = 1 ∧
      (∀ c : v.adicCompletion X.B.I.F, r ((1 : X.B.I.E) ⊗ₜ[X.B.I.F] c) = c) ∧
      (∀ x ∈ Formalism.UG.tensInt (F := X.B.I.F) (v.adicCompletion X.B.I.F) (Formalism.UG.intOE X.B.I.E)
          (v.adicCompletionIntegers X.B.I.F).toSubring, r x ∈ v.adicCompletionIntegers X.B.I.F) ∧
      ∀ x, Formalism.UG.prV (E := X.B.I.E) v X.ew * x = x →
        x = ((1 : X.B.I.E) ⊗ₜ[X.B.I.F] r x) * Formalism.UG.prV (E := X.B.I.E) v X.ew := by sorry

-- Prove2me | Theorems.hex_d3.hex_bd.Thm_Formalism_L2_SG_Pf_ew_split_holds
-- name    : Formalism.L2.SG.Pf.ew_split_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:46:09.326022+00:00
-- url     : https://prove2.me/theorems/d3bdfd72-7505-5c4f-8d27-7d67294de379
-- title:
--   Pf: ew split holds
-- statement:
--   The Pf construction uses the ew split holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/TypedLoc.lean#L736-L738
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/TypedLoc.lean#L736-L738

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

theorem Formalism.L2.SG.Pf.ew_split_holds (v : HeightOneSpectrum (𝓞 X.B.I.F)) (hv : ((X.B.g : ℕ) : 𝓞 X.B.I.F) ∈ v.asIdeal) :
    Formalism.UG.prV (E := X.B.I.E) v X.ew + Formalism.UG.sigR X.B.I.cm.sig (v.adicCompletion X.B.I.F) (Formalism.UG.prV (E := X.B.I.E) v X.ew) = 1 := by sorry

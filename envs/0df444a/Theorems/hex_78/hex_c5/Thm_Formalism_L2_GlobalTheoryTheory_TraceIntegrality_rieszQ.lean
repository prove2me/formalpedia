-- Prove2me | Theorems.hex_78.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_rieszQ
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.rieszQ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:36:42.37123+00:00
-- url     : https://prove2.me/theorems/78c5bb69-d3bd-4ca5-82b7-75600e9d35ee
-- title:
--   Trace Integrality: riesz Q
-- statement:
--   The Trace Integrality construction uses the riesz Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/MapIntRatComplex.lean#L80-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/MapIntRatComplex.lean#L80-L108

import Definitions.hex_7d.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDualGen
import Definitions.hex_09.hex_bc.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQRowAct
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_d7.hex_0e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MapIntRatComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.rieszQ {κ : Type} (V : Submodule ℚ (MvPolynomial κ ℚ)) [FiniteDimensional ℚ V] (φ : V →ₗ[ℚ] ℚ) :
    ∃ p ∈ V, ∀ v : V, fockQ p (v : MvPolynomial κ ℚ) = φ v := by sorry

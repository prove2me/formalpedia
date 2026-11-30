-- Prove2me | Theorems.hex_cf.hex_45.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_map_smul_gen
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.map_smul_gen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:05:27.176141+00:00
-- url     : https://prove2.me/theorems/cf4544d5-10e9-50cb-b65e-ca91c82d7325
-- title:
--   Trace Integrality: map smul gen
-- statement:
--   The Trace Integrality construction uses the map smul gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ApplyWordMemDualGen.lean#L172-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ApplyWordMemDualGen.lean#L172-L174

import Definitions.hex_f8.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDual
import Definitions.hex_2f.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PNabla
import Definitions.hex_7d.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDualGen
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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.map_smul_gen {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {κ : Type} (c : R) (f : MvPolynomial κ R) :
    map φ (c • f) = φ c • map φ f := by sorry

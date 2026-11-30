-- Prove2me | Theorems.hex_d2.hex_d5.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_map_xiB
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.map_xiB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:02:53.252038+00:00
-- url     : https://prove2.me/theorems/d2d5137c-e372-5153-8ae0-4a719bfc979e
-- title:
--   Trace Integrality: map xi B
-- statement:
--   The Trace Integrality construction uses the map xi B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ApplyWordMemDualGen.lean#L165-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ApplyWordMemDualGen.lean#L165-L170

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.map_xiB {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ} (lam σ : Fin n → ℕ) :
    map φ (Formalism.BranchingDeterminantCap.xiB R lam σ) = Formalism.BranchingDeterminantCap.xiB S lam σ := by sorry

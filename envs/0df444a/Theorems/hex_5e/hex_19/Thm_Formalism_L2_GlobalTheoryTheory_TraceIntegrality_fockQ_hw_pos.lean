-- Prove2me | Theorems.hex_5e.hex_19.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fockQ_hw_pos
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.fockQ_hw_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:19:01.345357+00:00
-- url     : https://prove2.me/theorems/5e193d9f-5915-5ee1-9b25-4fa255ee48c9
-- title:
--   Trace Integrality: fock Q hw pos
-- statement:
--   The Trace Integrality construction uses the fock Q hw pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/MapIntRatComplex.lean#L110-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/MapIntRatComplex.lean#L110-L111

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.fockQ_hw_pos {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ) : 0 < fockQ (hw ℚ hn ν) (hw ℚ hn ν) := by sorry

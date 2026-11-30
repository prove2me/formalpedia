-- Prove2me | Theorems.hex_c5.hex_91.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_detPow_eq
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.detPow_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:37:42.562191+00:00
-- url     : https://prove2.me/theorems/c5913c2d-ca05-52bf-b168-873a2c3f4b3e
-- title:
--   Trace Integrality: det Pow eq
-- statement:
--   The Trace Integrality construction uses the det Pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L218-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L218-L222

import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.detPow_eq {n : ℕ} (g : GL (Fin n) ℂ) (c : ℤ) (hc : 0 ≤ c) :
    detPow ℂ n g c = (g : Matrix (Fin n) (Fin n) ℂ).det ^ c.toNat := by sorry

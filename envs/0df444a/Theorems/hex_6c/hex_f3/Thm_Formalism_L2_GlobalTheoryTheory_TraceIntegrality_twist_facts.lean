-- Prove2me | Theorems.hex_6c.hex_f3.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_twist_facts
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.twist_facts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:36:33.141243+00:00
-- url     : https://prove2.me/theorems/6cf3c173-b57c-5ea9-9fc8-24afe552d7f0
-- title:
--   Trace Integrality: twist facts
-- statement:
--   The Trace Integrality construction uses the twist facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L82-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L82-L100

import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.twist_facts {n : ℕ} (lt : DomWeight (n + 1)) (sg : DomWeight n) (h0 : lt.w (Fin.last n) = 0)
    (hI : Interlace lt sg) :
    (∀ v ∈ weyl ℂ n n le_rfl sg.natW, dpow n sg.detShift.toNat * v ∈ weyl ℂ n n le_rfl (sgNat sg)) ∧
    dpow n sg.detShift.toNat * hw ℂ le_rfl sg.natW = hw ℂ le_rfl (sgNat sg) ∧
    (∀ v ∈ weyl ℂ n n le_rfl sg.natW,
      fockF (dpow n sg.detShift.toNat * v) (dpow n sg.detShift.toNat * v) /
          fockF (hw ℂ le_rfl (sgNat sg)) (hw ℂ le_rfl (sgNat sg)) =
        fockF v v / fockF (hw ℂ le_rfl sg.natW) (hw ℂ le_rfl sg.natW)) := by sorry

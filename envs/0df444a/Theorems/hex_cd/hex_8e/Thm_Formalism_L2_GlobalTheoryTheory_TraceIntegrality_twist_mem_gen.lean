-- Prove2me | Theorems.hex_cd.hex_8e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_twist_mem_gen
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.twist_mem_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:16:34.2659+00:00
-- url     : https://prove2.me/theorems/cd8e3ca1-6b2d-58e4-8326-abb7cbd7fc3a
-- title:
--   Trace Integrality: twist mem gen
-- statement:
--   The Trace Integrality construction uses the twist mem gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/MapIntRatComplex.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/MapIntRatComplex.lean#L20-L30

import Definitions.hex_7d.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDualGen
import Definitions.hex_09.hex_bc.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQRowAct
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_d7.hex_0e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MapIntRatComplex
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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.twist_mem_gen (R : Type) [CommRing R] {n : ℕ} (lt : DomWeight (n + 1)) (sg : DomWeight n)
    (h0 : lt.w (Fin.last n) = 0) (hI : Interlace lt sg) :
    ∀ v ∈ weyl R n n le_rfl sg.natW, dpowR R n sg.detShift.toNat * v ∈ weyl R n n le_rfl (sgNat sg) := by sorry

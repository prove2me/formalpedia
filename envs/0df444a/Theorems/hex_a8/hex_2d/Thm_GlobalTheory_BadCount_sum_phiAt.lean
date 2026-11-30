-- Prove2me | Theorems.hex_a8.hex_2d.Thm_GlobalTheory_BadCount_sum_phiAt
-- name    : GlobalTheory.BadCount.sum_phiAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:37:56.507585+00:00
-- url     : https://prove2.me/theorems/a82dd47a-f19d-40e6-bd5b-ab8068cccce4
-- title:
--   Bad Count: sum phi At
-- statement:
--   The Bad Count construction uses the sum phi At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffOneRealOfIdem.lean#L168-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffOneRealOfIdem.lean#L168-L177

import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeMulLeftIdempotentGroupAlgebra
import Definitions.hex_ec.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriSubOnePow
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffOneRealOfIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
noncomputable section
open GlobalTheory GlobalTheory.BadCount
open Polynomial
variable (D : D7)

theorem GlobalTheory.BadCount.sum_phiAt (k : Fin 2) (ψ₀ : AddChar (ZMod (D.host.g k)) ℂ) (f : (ZMod (D.host.g k))[X])
    [Fintype (GL (Fin D.R.r) (ZMod (D.host.g k)))] :
    ∑ u, phiAt D k ψ₀ f u = cardU D k * (eUk D k ψ₀ * D.ntypes.eSer k f).coeff 1 := by sorry

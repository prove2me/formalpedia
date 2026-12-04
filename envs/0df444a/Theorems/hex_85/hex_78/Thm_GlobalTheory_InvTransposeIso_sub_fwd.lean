-- Prove2me | Theorems.hex_85.hex_78.Thm_GlobalTheory_InvTransposeIso_sub_fwd
-- name    : GlobalTheory.InvTransposeIso.sub_fwd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:13:19.171616+00:00
-- url     : https://prove2.me/theorems/8578a27c-dc32-54e5-a10f-86a5a11c4f3e
-- title:
--   Inv Transpose Iso: sub fwd
-- statement:
--   The Inv Transpose Iso construction uses the sub fwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsUnitaryEquivInvTransposeOfGramInv.lean#L186-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsUnitaryEquivInvTransposeOfGramInv.lean#L186-L188

import Mathlib
import Definitions.hex_a9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsReading
import Definitions.hex_f2.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryEquivInvTransposeOfGramInv
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.InvTransposeIso
variable {D : D7}

theorem GlobalTheory.InvTransposeIso.sub_fwd {V W : HSp D} (e : Fin V.rank ≃ Fin W.rank) (h : V.gram⁻¹ = -(W.gramᵀ.submatrix e e))
    (g : GA D V) : (Formalism.L2.Theta.mt W (fwd e h g)).submatrix e e = (Formalism.L2.Theta.mt V g⁻¹)ᵀ := by sorry

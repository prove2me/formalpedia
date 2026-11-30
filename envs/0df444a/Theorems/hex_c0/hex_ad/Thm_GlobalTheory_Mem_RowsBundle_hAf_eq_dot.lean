-- Prove2me | Theorems.hex_c0.hex_ad.Thm_GlobalTheory_Mem_RowsBundle_hAf_eq_dot
-- name    : GlobalTheory.Mem.RowsBundle.hAf_eq_dot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:52:35.586122+00:00
-- url     : https://prove2.me/theorems/c0ade255-892c-544b-b058-85f470fbb6a1
-- title:
--   Rows Bundle: h Af eq dot
-- statement:
--   The Rows Bundle construction uses the h Af eq dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MulVecMemConjSmulOfAdjoint.lean#L98-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MulVecMemConjSmulOfAdjoint.lean#L98-L100

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_16.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtIdMulSupNatCastConj
import Definitions.hex_89.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemExtIdSmulIff
import Definitions.hex_20.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsProdLeOfIsRadical
import Definitions.hex_e8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulVecMemConjSmulOfAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S GlobalTheory.RowLev GlobalTheory.RowLev.Inhab NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Pointwise Classical
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RowsBundle
variable {I : AutInst}

theorem GlobalTheory.Mem.RowsBundle.hAf_eq_dot (u v : Fin I.n → I.E ⊗[I.F] Af I.F) : hAf I u v =
    (fun i => sigR I.cm.sig (Af I.F) (u i)) ⬝ᵥ (I.J.map (inclE (F := I.F) (Af I.F)) *ᵥ v) := by sorry

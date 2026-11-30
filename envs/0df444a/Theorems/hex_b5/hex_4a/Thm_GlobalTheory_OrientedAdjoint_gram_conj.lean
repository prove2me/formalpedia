-- Prove2me | Theorems.hex_b5.hex_4a.Thm_GlobalTheory_OrientedAdjoint_gram_conj
-- name    : GlobalTheory.OrientedAdjoint.gram_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:41:01.768904+00:00
-- url     : https://prove2.me/theorems/b54a4f1d-f371-53df-8147-e0ff01cae5fb
-- title:
--   Oriented Adjoint: gram conj
-- statement:
--   The Oriented Adjoint construction uses the gram conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramMulInv.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramMulInv.lean#L39-L41

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_89.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMulInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open GlobalTheory.DualPairCheck
open scoped TensorProduct
open GlobalTheory GlobalTheory.OrientedAdjoint
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.OrientedAdjoint.gram_conj (V : HSp D) : ((V.gram.map (incA D)).map (cA D))ᵀ = V.gram.map (incA D) := by sorry

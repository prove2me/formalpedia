-- Prove2me | Theorems.hex_b0.hex_d8.Thm_GlobalTheory_UnipLevi_map_inv_gram
-- name    : GlobalTheory.UnipLevi.map_inv_gram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:55:24.13596+00:00
-- url     : https://prove2.me/theorems/b0d839c9-6f7d-5a0c-9bab-8531e9604f52
-- title:
--   Unip Levi: map inv gram
-- statement:
--   The Unip Levi construction uses the map inv gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentLeviMatrixActionIdentity.lean#L373-L379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentLeviMatrixActionIdentity.lean#L373-L379

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_91.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentLeviMatrixActionIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnipLevi
open Formalism.UG
variable {R : Type} [CommRing R]

theorem GlobalTheory.UnipLevi.map_inv_gram {D : D7} (V : HSp D) :
    (V.gram.map (incA D) : Matrix (Fin V.rank) (Fin V.rank) (AE D)) * V.gram⁻¹.map (incA D) = 1 ∧
      (V.gram⁻¹.map (incA D) : Matrix (Fin V.rank) (Fin V.rank) (AE D)) * V.gram.map (incA D) = 1 := by sorry

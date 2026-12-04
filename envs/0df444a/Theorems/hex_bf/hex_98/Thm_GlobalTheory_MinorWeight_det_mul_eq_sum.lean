-- Prove2me | Theorems.hex_bf.hex_98.Thm_GlobalTheory_MinorWeight_det_mul_eq_sum
-- name    : GlobalTheory.MinorWeight.det_mul_eq_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:19:50.869655+00:00
-- url     : https://prove2.me/theorems/bf98b228-c806-5fff-850f-e4c595a310ae
-- title:
--   Minor Weight: det mul eq sum
-- statement:
--   The Minor Weight construction uses the det mul eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MinorProductTorusWeightBlockTranslates.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MinorProductTorusWeightBlockTranslates.lean#L8-L14

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinorProductTorusWeightBlockTranslates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MinorWeight

theorem GlobalTheory.MinorWeight.det_mul_eq_sum {R : Type} [CommRing R] {k m : ℕ} (A : Matrix (Fin k) (Fin m) R) (B : Matrix (Fin m) (Fin k) R) :
    (A * B).det = ∑ f : Fin k → Fin m, (∏ β, B (f β) β) * (A.submatrix id f).det := by sorry

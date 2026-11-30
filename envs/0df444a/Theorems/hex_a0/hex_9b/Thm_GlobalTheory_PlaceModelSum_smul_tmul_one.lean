-- Prove2me | Theorems.hex_a0.hex_9b.Thm_GlobalTheory_PlaceModelSum_smul_tmul_one
-- name    : GlobalTheory.PlaceModelSum.smul_tmul_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:16:10.181771+00:00
-- url     : https://prove2.me/theorems/a09b0736-7966-5cfd-b61a-00bb4e9d3cee
-- title:
--   Place Model Sum: smul tmul one
-- statement:
--   The Place Model Sum construction uses the smul tmul one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOrEqOfPlaceIdem.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOrEqOfPlaceIdem.lean#L15-L17

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceModelSum
open GlobalTheory.PlaceModel

theorem GlobalTheory.PlaceModelSum.smul_tmul_one {F A E : Type} [Field F] [CommRing A] [CommRing E] [Algebra F A] [Algebra F E]
    (t : F) (a : A) : (t • a) ⊗ₜ[F] (1 : E) = a ⊗ₜ[F] algebraMap F E t := by sorry

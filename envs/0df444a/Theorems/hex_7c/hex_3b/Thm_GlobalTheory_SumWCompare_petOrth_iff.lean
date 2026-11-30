-- Prove2me | Theorems.hex_7c.hex_3b.Thm_GlobalTheory_SumWCompare_petOrth_iff
-- name    : GlobalTheory.SumWCompare.petOrth_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:16:13.986047+00:00
-- url     : https://prove2.me/theorems/7c3b8379-f08a-5d69-990f-6f763062b2e1
-- title:
--   Sum WCompare: pet Orth iff
-- statement:
--   The Sum WCompare construction uses the pet Orth iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumWIffGoodFormsOrthSum.lean#L294-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumWIffGoodFormsOrthSum.lean#L294-L298

import Mathlib
import Definitions.hex_72.hex_6a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GoodIdempotentBadPlaces
import Definitions.hex_a0.hex_0d.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GoodReductionModelReading
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_37.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWIffGoodFormsOrthSum
import Theorems.hex_9c.hex_a7.Thm_Formalism_L2_DIV_mem_primesOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR Formalism.IndefR.Mult
open Formalism.L2.DIV (Pl kP primesOf IsTypeDatum G0 IsGenericPsi mem_primesOf)
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.SumWCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters.factPrime
variable {D : D7}

theorem GlobalTheory.SumWCompare.petOrth_iff {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (T T' : MMap M) :
    GoodReductionModelReading.PetOrth M T T' ↔ ∀ (μ : Measure (GA D V)) (𝓕 : Set (GA D V)), μ.IsHaarMeasure →
      IsFundamentalDomain (GQ V) 𝓕 μ → IsMultIP M μ 𝓕 T T' 0 := by sorry

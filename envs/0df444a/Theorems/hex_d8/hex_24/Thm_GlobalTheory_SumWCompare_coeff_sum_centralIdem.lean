-- Prove2me | Theorems.hex_d8.hex_24.Thm_GlobalTheory_SumWCompare_coeff_sum_centralIdem
-- name    : GlobalTheory.SumWCompare.coeff_sum_centralIdem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:15:44.86446+00:00
-- url     : https://prove2.me/theorems/d82433ef-70d8-5998-ace7-4176a53c28fb
-- title:
--   Sum WCompare: coeff sum central Idem
-- statement:
--   The Sum WCompare construction uses the coeff sum central Idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumWIffGoodFormsOrthSum.lean#L159-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumWIffGoodFormsOrthSum.lean#L159-L174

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

theorem GlobalTheory.SumWCompare.coeff_sum_centralIdem {G G' : Type} [Group G] [Finite G] [Group G'] [Finite G'] (φ : G' ≃* G)
    {A : Set (G → ℂ)} (hA : A.Finite) {B : Set (G' → ℂ)} (hB : B.Finite) (h : B = (fun τ => τ ∘ φ) '' A) (x : G') :
    (∑ τ ∈ hA.toFinset, LevelCuspCharacters.centralIdem τ).coeff (φ x) = (∑ τ ∈ hB.toFinset, LevelCuspCharacters.centralIdem τ).coeff x := by sorry

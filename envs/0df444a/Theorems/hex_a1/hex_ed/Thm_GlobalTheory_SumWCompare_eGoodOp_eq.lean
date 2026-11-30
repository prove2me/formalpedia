-- Prove2me | Theorems.hex_a1.hex_ed.Thm_GlobalTheory_SumWCompare_eGoodOp_eq
-- name    : GlobalTheory.SumWCompare.eGoodOp_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:15:42.271232+00:00
-- url     : https://prove2.me/theorems/a1ed33bc-5556-50ff-91ec-e711f0b9b986
-- title:
--   Sum WCompare: e Good Op eq
-- statement:
--   The Sum WCompare construction uses the e Good Op eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumWIffGoodFormsOrthSum.lean#L268-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumWIffGoodFormsOrthSum.lean#L268-L276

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
variable {pb : Fin 2 → 𝓞 D.host.E} (h : IsTypeDatum D.host.g pb) (pl : LevelCuspCharacters.Sq D.host ≃ ↥(GoodIdempotentBadPlaces.typePl pb))
  (red : ∀ v : LevelCuspCharacters.Sq D.host, kP (pl v).1 ≃+* ZMod (D.host.g v.1))

theorem GlobalTheory.SumWCompare.eGoodOp_eq (om : ∀ i : Fin 2, (ZMod (D.host.g i))ˣ →* ℂˣ) (ψ : ∀ w : Pl D.host.E, AddChar (kP w) ℂ) (j : ℕ)
    (hj : (D.sp.W j).rank = D.R.r) (β : GL (Fin (D.sp.W j).rank) (Lev.EAf D)) :
    GoodReductionModelReading.eGoodOp (D.sp.W j) hj β ψ pl red om = GoodIdempotentBadPlaces.eW h om ψ j β := by sorry

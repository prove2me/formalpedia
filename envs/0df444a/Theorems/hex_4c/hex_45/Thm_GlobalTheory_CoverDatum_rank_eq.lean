-- Prove2me | Theorems.hex_4c.hex_45.Thm_GlobalTheory_CoverDatum_rank_eq
-- name    : GlobalTheory.CoverDatum.rank_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:55:36.108116+00:00
-- url     : https://prove2.me/theorems/4c457443-673d-5806-be98-f26805aad2f6
-- title:
--   Cover Datum: rank eq
-- statement:
--   The Cover Datum construction uses the rank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOfRhoEqZero.lean#L87-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOfRhoEqZero.lean#L87-L100

import Mathlib
import Definitions.hex_b2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerDatTuple
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_1c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BaseRatAtOfPhaseOne
import Definitions.hex_36.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicLiftEqGeometricClassSumAllTuples
import Definitions.hex_58.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameConstantsOfCharacterisationCore
import Definitions.hex_eb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstUpToCenter
import Definitions.hex_15.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EmbeddingsDifferOnInteger
import Definitions.hex_b8.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReadsOnlyOmegaFree
import Definitions.hex_fc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEmbeddingIdealLevel
import Definitions.hex_b2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsometryInGam
import Definitions.hex_d0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHalfOfSmul
import Definitions.hex_be.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstEqInvChar
import Definitions.hex_17.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfRhoEqZero
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_93.hex_5d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardHermitianSpace_rank_eq
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_6f.hex_43.Thm_GlobalTheory_ShortMove_rank_eq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverDatum
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.IndefR.Datum
variable {E : Type} [Field E] [NumberField E]
variable {La : Type} [AddCommGroup La] [Module (𝓞 E) La] {r : ℕ} (τ : 𝓞 E ≃+* 𝓞 E) (ρ : ∀ P : Pl E, Fin r → La →+ kP P)
  (hs : ∀ (P : Pl E) (a : Fin r) (t : 𝓞 E) (x : La), ρ P a (t • x) = Ideal.Quotient.mk P.asIdeal (τ t) * ρ P a x)
include hs

theorem GlobalTheory.CoverDatum.rank_eq {n : ℕ} {P : Pl E} (N : Submodule (𝓞 E) La) (hN : ∀ x ∈ N, ∀ a, ρ P a x = 0)
    (hon : ∀ t : Fin r → kP P, ∃ x, ∀ a, ρ P a x = t a) (x : Fin n → La)
    (hx : Submodule.span (𝓞 E) (Set.range x) ⊔ N = ⊤) : (Matrix.of fun b a => ρ P a (x b)).rank = r := by sorry

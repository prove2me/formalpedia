-- Prove2me | Theorems.hex_bf.hex_41.Thm_GlobalTheory_ChowExists_comap_map_eq
-- name    : GlobalTheory.ChowExists.comap_map_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:19:19.645053+00:00
-- url     : https://prove2.me/theorems/bf41f550-7e84-534b-bf30-8e4da3a37935
-- title:
--   Chow Exists: comap map eq
-- statement:
--   The Chow Exists construction uses the comap map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChowFormIntExistsAndChowFormExists.lean#L165-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChowFormIntExistsAndChowFormExists.lean#L165-L202

import Mathlib
import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_7b.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChowFormOfHomogeneousPrimeKrullDim
import Definitions.hex_b4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealQuotientHilbertPolyConeIdealEqFieldDegree
import Definitions.hex_ab.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FieldDegreeLeChowFormDegreeAlgebraicPoint
import Definitions.hex_9a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormDegreeLeFieldDegreeAlgebraicPoint
import Definitions.hex_93.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealQuotientHilbertPolyMapBaseChange
import Definitions.hex_92.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimeMapRationalFunctionsGenericLinearFormNotM
import Definitions.hex_e0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeSaturationGenericHyperplaneSection
import Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAndHilbertPolyEqOfPrimeInSaturation
import Definitions.hex_89.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChowFormGenericHyperplaneSection
import Definitions.hex_67.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormIntExistsAndChowFormExists
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.ChowExists
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] {N : ℕ}

theorem GlobalTheory.ChowExists.comap_map_eq {L σ : Type} [Field L] [Algebra K L] (I : Ideal (MvPolynomial σ K)) :
    (I.map (MvPolynomial.map (algebraMap K L) : MvPolynomial σ K →+* MvPolynomial σ L)).comap
      (MvPolynomial.map (algebraMap K L) : MvPolynomial σ K →+* MvPolynomial σ L) = I := by sorry

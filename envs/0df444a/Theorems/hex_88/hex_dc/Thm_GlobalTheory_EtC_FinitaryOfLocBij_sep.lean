-- Prove2me | Theorems.hex_88.hex_dc.Thm_GlobalTheory_EtC_FinitaryOfLocBij_sep
-- name    : GlobalTheory.EtC.FinitaryOfLocBij.sep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:39:57.007357+00:00
-- url     : https://prove2.me/theorems/88dc05a7-b435-57a3-b564-108272f0e118
-- title:
--   Finitary Of Loc Bij: sep
-- statement:
--   The Finitary Of Loc Bij construction uses the sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitaryOfLocallyBijectiveFromFilteredFunctor.lean#L71-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitaryOfLocallyBijectiveFromFilteredFunctor.lean#L71-L80

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_21.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCoverModelOfIsColimit
import Definitions.hex_32.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreservesFilteredColimitsModuleCatIffForgetIffEl
import Definitions.hex_7f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsColimitPushoutUnder
import Definitions.hex_20.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsSepGlueOfSurjectiveFamily
import Definitions.hex_ce.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafSectionEqZeroAtStageOfFilteredColimitStatement
import Definitions.hex_b7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitaryOfLocallyBijectiveFromFilteredFunctor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.FinitaryOfLocBij
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.FinitaryOfLocBij.sep (F : Shv R) {ι : Type} {A : CommRingCat.{0}} {C : ι → CommRingCat.{0}}
    (e : ∀ i, A ⟶ C i) (he : ∀ i, (e i).hom.Etale)
    (hcov : ∀ p : Spec A, ∃ i v, Spec.map (e i) v = p) (y z : (onRings F).obj A)
    (h : ∀ i, ((onRings F).map (e i)).hom y = ((onRings F).map (e i)).hom z) : y = z := by sorry

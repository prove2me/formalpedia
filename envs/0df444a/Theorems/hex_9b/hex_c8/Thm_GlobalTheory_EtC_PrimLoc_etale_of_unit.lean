-- Prove2me | Theorems.hex_9b.hex_c8.Thm_GlobalTheory_EtC_PrimLoc_etale_of_unit
-- name    : GlobalTheory.EtC.PrimLoc.etale_of_unit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:30:50.007979+00:00
-- url     : https://prove2.me/theorems/9bc825ec-876e-5c31-a7e1-c6033eb197cd
-- title:
--   Prim Loc: etale of unit
-- statement:
--   The Prim Loc construction uses the etale of unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleLocalPrimitiveRootAndRootsOfUnity.lean#L114-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleLocalPrimitiveRootAndRootsOfUnity.lean#L114-L119

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_34.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCover
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdProperties
import Definitions.hex_60.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAdjoinRootXPowSubC
import Definitions.hex_f9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PrimLoc
open Polynomial

theorem GlobalTheory.EtC.PrimLoc.etale_of_unit {A : Type} [CommRing A] (f : A[X]) (hm : f.Monic) (h : IsUnit (AdjoinRoot.mk f (derivative f))) :
    Algebra.Etale A (AdjoinRoot f) := by sorry

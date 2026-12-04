-- Prove2me | Theorems.hex_64.hex_f2.Thm_GlobalTheory_CurveNbhdKill_locKer_coprime
-- name    : GlobalTheory.CurveNbhdKill.locKer_coprime
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:38:19.459096+00:00
-- url     : https://prove2.me/theorems/64f2477c-eac4-5ba0-935d-41bcac6a859a
-- title:
--   Curve Nbhd Kill: loc Ker coprime
-- statement:
--   The Curve Nbhd Kill construction uses the loc Ker coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleLocalVanishingCohomology.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleLocalVanishingCohomology.lean#L22-L30

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_89.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayHomCompAlgebraMap
import Definitions.hex_85.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleProdOfEtaleStatement
import Definitions.hex_cd.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFieldAtPrimeIsSepClosedOfFiniteTypeStatement
import Definitions.hex_0f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DedekindPowerLocalization
import Definitions.hex_f8.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAwayQuotientEqLocalizationStatement
import Definitions.hex_e0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNeighbourhoodKillsClass
import Definitions.hex_0a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproximationQuotientsAgree
import Definitions.hex_03.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMaximalContaining
import Definitions.hex_a7.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ContrAtEqComapMap
import Definitions.hex_f1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalVanishingCohomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GlobalTheory.AffineCurveNbhd
noncomputable section
open GlobalTheory GlobalTheory.CurveNbhdKill

theorem GlobalTheory.CurveNbhdKill.locKer_coprime {B : Type} [CommRing B] [IsDedekindDomain B] (f : B) (hf : f ≠ 0) (P P' : Ideal B)
    (hP : P.IsMaximal) (hP' : P'.IsMaximal) (hne : P ≠ P') :
    IsCoprime (locKer f P hP.isPrime) (locKer f P' hP'.isPrime) := by sorry

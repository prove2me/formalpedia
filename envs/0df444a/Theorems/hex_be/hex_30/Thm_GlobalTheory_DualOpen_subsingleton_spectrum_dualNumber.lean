-- Prove2me | Theorems.hex_be.hex_30.Thm_GlobalTheory_DualOpen_subsingleton_spectrum_dualNumber
-- name    : GlobalTheory.DualOpen.subsingleton_spectrum_dualNumber
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:31:40.147668+00:00
-- url     : https://prove2.me/theorems/be308310-8d31-561f-8a3d-1fa07c5bb15d
-- title:
--   Dual Open: subsingleton spectrum dual Number
-- statement:
--   The Dual Open construction uses the subsingleton spectrum dual Number property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonSpectrumDualNumber.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonSpectrumDualNumber.lean#L19-L31

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsIsoSpMapDnFst
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_5e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveLineBundleFamilyCalculusRulesStatement
import Definitions.hex_51.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberFieldHomFlatSurjectiveStatement
import Definitions.hex_56.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftMonoOfFpqcCoverLiftStatement
import Definitions.hex_c6.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonoFiniteTypeAgreementLocusInjectiveFamilStatement
import Definitions.hex_35.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonSpectrumDualNumber
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.DualOpen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DualOpen

theorem GlobalTheory.DualOpen.subsingleton_spectrum_dualNumber (K : Type) [Field K] : Subsingleton (PrimeSpectrum (DualNumber K)) := by sorry

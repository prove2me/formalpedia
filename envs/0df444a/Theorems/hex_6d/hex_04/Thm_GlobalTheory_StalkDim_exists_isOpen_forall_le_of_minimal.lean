-- Prove2me | Theorems.hex_6d.hex_04.Thm_GlobalTheory_StalkDim_exists_isOpen_forall_le_of_minimal
-- name    : GlobalTheory.StalkDim.exists_isOpen_forall_le_of_minimal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T23:15:33.176462+00:00
-- url     : https://prove2.me/theorems/6d04a61c-70a7-513c-bef9-0e80da085ff1
-- title:
--   Stalk Dim: exists is Open forall le of minimal
-- statement:
--   The Stalk Dim construction uses the exists is Open forall le of minimal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrdegResidueFieldOfIsOpenImmersion.lean#L92-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrdegResidueFieldOfIsOpenImmersion.lean#L92-L111

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_c4.hex_2a.Def_Formalism_LocalToGlobal_ProjectiveLattices_KapTrdegPf
import Definitions.hex_69.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIsOpenImmersionIsStandardSmoothOfRelativeD
import Definitions.hex_31.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RingKrullDimQuotientAddOneOfMemMinimalPrimesSup
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsAlgebraicIndependentGenericPoint
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_3d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrdegResidueFieldOfIsOpenImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.StalkDim

theorem GlobalTheory.StalkDim.exists_isOpen_forall_le_of_minimal (A : Type) [CommRing A] [IsNoetherianRing A] (q : PrimeSpectrum A)
    (hq : ∀ r : PrimeSpectrum A, r ≤ q → r = q) :
    ∃ W : Set (PrimeSpectrum A), IsOpen W ∧ q ∈ W ∧ ∀ r ∈ W, q ≤ r := by sorry

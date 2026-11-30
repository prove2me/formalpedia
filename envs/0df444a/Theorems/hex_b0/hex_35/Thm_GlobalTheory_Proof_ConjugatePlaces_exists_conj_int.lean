-- Prove2me | Theorems.hex_b0.hex_35.Thm_GlobalTheory_Proof_ConjugatePlaces_exists_conj_int
-- name    : GlobalTheory.Proof.ConjugatePlaces.exists_conj_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:19:11.641068+00:00
-- url     : https://prove2.me/theorems/b03520a6-65fe-5d31-a1bc-cb6a2dec356d
-- title:
--   Conjugate Places: exists conj int
-- statement:
--   The Conjugate Places construction uses the exists conj int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjugatePlaces.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjugatePlaces.lean#L29-L30

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f2.hex_c2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SplitPlaceTypes
import Definitions.hex_e4.hex_65.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SplitPlacesEmbeddingType
import Definitions.hex_0d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NotDvdDiscrHost
import Definitions.hex_a4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugatePlaces
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ConjugatePlaces
open GlobalTheory.IndefiniteRowSideFullHecke
variable {R : Ranks} (H : Host R)

theorem GlobalTheory.Proof.ConjugatePlaces.exists_conj_int (x : 𝓞 H.E) : ∃ y : 𝓞 H.E, (y : H.E) = H.conj (x : H.E) := by sorry

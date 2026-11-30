-- Prove2me | Theorems.hex_bf.hex_7a.Thm_GlobalTheory_Proof_ConjugatePlaces_conj_conj
-- name    : GlobalTheory.Proof.ConjugatePlaces.conj_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:14:32.177875+00:00
-- url     : https://prove2.me/theorems/bf7a1f1c-c7b5-5281-8ac7-63c261f53049
-- title:
--   Conjugate Places: conj conj
-- statement:
--   The Conjugate Places construction uses the conj conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjugatePlaces.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjugatePlaces.lean#L21-L27

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f2.hex_c2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SplitPlaceTypes
import Definitions.hex_e4.hex_65.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SplitPlacesEmbeddingType
import Definitions.hex_0d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NotDvdDiscrHost
import Definitions.hex_a4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugatePlaces
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj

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

theorem GlobalTheory.Proof.ConjugatePlaces.conj_conj (x : H.E) : H.conj (H.conj x) = x := by sorry

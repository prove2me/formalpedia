-- Prove2me | Theorems.hex_af.hex_79.Thm_DiscreteGroups_sglob_DzType_wRev_mul_apply
-- name    : DiscreteGroups.sglob.DzType.wRev_mul_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:50:52.954858+00:00
-- url     : https://prove2.me/theorems/af79ed6b-8b18-412d-8d39-ac4ec0f64aa8
-- title:
--   Dz Type: w Rev mul apply
-- statement:
--   The Dz Type construction uses the w Rev mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenMat.lean#L53-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenMat.lean#L53-L59

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_01.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsGenericDetRepTwo_461173a5118a9903
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_3e.hex_e7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {R : Type} [CommRing R] {m : ℕ}

theorem DiscreteGroups.sglob.DzType.wRev_mul_apply (M : GL (Fin m) R) (i j : Fin m) :
    ((wRev R m * M : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) i j = (M : Matrix (Fin m) (Fin m) R) (Fin.rev i) j := by sorry

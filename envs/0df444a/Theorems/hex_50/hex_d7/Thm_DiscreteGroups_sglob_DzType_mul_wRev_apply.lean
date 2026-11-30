-- Prove2me | Theorems.hex_50.hex_d7.Thm_DiscreteGroups_sglob_DzType_mul_wRev_apply
-- name    : DiscreteGroups.sglob.DzType.mul_wRev_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:50:50.35832+00:00
-- url     : https://prove2.me/theorems/50d7c37a-60b5-4b48-a548-67d8fe1e6d90
-- title:
--   Dz Type: mul w Rev apply
-- statement:
--   The Dz Type construction uses the mul w Rev apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenMat.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenMat.lean#L61-L68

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

theorem DiscreteGroups.sglob.DzType.mul_wRev_apply (M : GL (Fin m) R) (i j : Fin m) :
    ((M * wRev R m : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) i j = (M : Matrix (Fin m) (Fin m) R) i (Fin.rev j) := by sorry

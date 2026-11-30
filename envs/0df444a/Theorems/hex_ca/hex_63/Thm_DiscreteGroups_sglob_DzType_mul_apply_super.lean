-- Prove2me | Theorems.hex_ca.hex_63.Thm_DiscreteGroups_sglob_DzType_mul_apply_super
-- name    : DiscreteGroups.sglob.DzType.mul_apply_super
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:53:45.900206+00:00
-- url     : https://prove2.me/theorems/ca638ff7-117f-4d6f-8ace-977c1255e868
-- title:
--   Dz Type: mul apply super
-- statement:
--   The Dz Type construction uses the mul apply super property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenMat.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenMat.lean#L17-L33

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

theorem DiscreteGroups.sglob.DzType.mul_apply_super {u c : GL (Fin m) R} (hu : u ∈ unipB R (Fin m)) (hc : c ∈ unipB R (Fin m))
    {i j : Fin m} (hij : j.val = i.val + 1) :
    ((u * c : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) i j =
      (u : Matrix (Fin m) (Fin m) R) i j + (c : Matrix (Fin m) (Fin m) R) i j := by sorry

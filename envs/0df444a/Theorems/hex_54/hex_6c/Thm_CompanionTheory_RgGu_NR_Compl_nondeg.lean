-- Prove2me | Theorems.hex_54.hex_6c.Thm_CompanionTheory_RgGu_NR_Compl_nondeg
-- name    : CompanionTheory.RgGu.NR.Compl.nondeg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:38:23.320017+00:00
-- url     : https://prove2.me/theorems/546c798d-bd34-5f55-86ec-72b86892870d
-- title:
--   Compl: nondeg
-- statement:
--   The Compl construction uses the nondeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/ComplementaryOf.lean#L57-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/ComplementaryOf.lean#L57-L78

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Definitions.hex_a1.hex_35.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HermApply
import Definitions.hex_ff.hex_ad.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_ComplementaryOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.NR
open CompanionTheory.RgGu.NR.Compl
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem CompanionTheory.RgGu.NR.Compl.nondeg {ρ : Representation ℂ G V} (hi : ρ.IsIrreducible) (C : V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ) (hC0 : C ≠ 0)
    (hCi : ∀ g v w, C (ρ g v) (ρ g w) = C v w) (v : V) (hv : v ≠ 0) : ∃ x, C v x ≠ 0 := by sorry

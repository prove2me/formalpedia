-- Prove2me | Theorems.hex_ce.hex_a4.Thm_PositivityTheory_RgGu_NR_Compl_nondeg
-- name    : PositivityTheory.RgGu.NR.Compl.nondeg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:01:33.017184+00:00
-- url     : https://prove2.me/theorems/cea4c8de-59f8-515a-b554-da59ce508826
-- title:
--   Compl: nondeg
-- statement:
--   The Compl construction uses the nondeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/ComplementaryOf.lean#L57-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/ComplementaryOf.lean#L57-L78

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_e2.hex_c2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SesquilinearFlipConj
import Definitions.hex_7c.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ComplementaryOf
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
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR
open PositivityTheory.RgGu.NR.Compl
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem PositivityTheory.RgGu.NR.Compl.nondeg {ρ : Representation ℂ G V} (hi : ρ.IsIrreducible) (C : V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ) (hC0 : C ≠ 0)
    (hCi : ∀ g v w, C (ρ g v) (ρ g w) = C v w) (v : V) (hv : v ≠ 0) : ∃ x, C v x ≠ 0 := by sorry

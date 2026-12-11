-- Prove2me | Theorems.hex_8f.hex_91.Thm_GlobalTheory_Desc_GaussComp_exists_indep
-- name    : GlobalTheory.Desc.GaussComp.exists_indep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:18:08.848352+00:00
-- url     : https://prove2.me/theorems/8f91b945-40c1-5681-a81a-2688b993b085
-- title:
--   Gauss Comp: exists indep
-- statement:
--   The Gauss Comp construction uses the exists indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussAtCompAlg.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussAtCompAlg.lean#L15-L28

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_68.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageRegSet
import Definitions.hex_bf.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAtCompAlg
import Theorems.hex_98.hex_94.Thm_GlobalTheory_UT_MixedConv_exists_indep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
set_option autoImplicit false
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.GaussComp

theorem GlobalTheory.Desc.GaussComp.exists_indep {T M I : Type} [CommRing T] [IsDomain T] [IsPrincipalIdealRing T] [AddCommGroup M] [Module T M]
    [Module.IsTorsionFree T M] [Finite I] (z : I → M) :
    ∃ (p : ℕ) (x : Fin p → M) (A : I → Fin p → T), LinearIndependent T x ∧ ∀ i, z i = ∑ l, A i l • x l := by sorry

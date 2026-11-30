-- Prove2me | Theorems.hex_9f.hex_75.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LevC_prod_succ___9132bf266a84
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_LevC_prod_succ___9132bf266a84
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:03:36.42948+00:00
-- url     : https://prove2.me/theorems/9f75798b-b1a1-5724-b9f7-2f5d9d888a26
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Lev C prod succ   9132bf266a84: P2 M Formalism Main Notions Unused Slot80 Lev C prod succ   9132bf266a84
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Lev C prod succ   9132bf266a84 construction uses the P2 M Formalism Main Notions Unused Slot80 Lev C prod succ   9132bf266a84 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ProdPsUnitE.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ProdPsUnitE.lean#L34-L39

import Definitions.hex_d6.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemOfSecEq
import Definitions.hex_66.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdPsUnitE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
open Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.PhiPowers
variable [IsDomain O] [NeZero n]

theorem P2M_Formalism_MainNotions_UnusedSlot80_LevC_prod_succ___9132bf266a84 (e : ℕ) (E : ℕ → ℕ) :
    ∏ s ∈ Finset.range (e + 1), ps W s ^ E s =
      W.φA (∏ s ∈ Finset.range e, ps W s ^ E (s + 1)) * ps W 0 ^ E 0 := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«LevC».«prod_succ_φ» := P2M_Formalism_MainNotions_UnusedSlot80_LevC_prod_succ___9132bf266a84

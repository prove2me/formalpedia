-- Prove2me | Theorems.hex_73.hex_32.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_mem_Z1D__480100e2035b
-- name    : P2M_Formalism_MainNotions_WachCoordinates_Br_mem_Z1D__480100e2035b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:57:45.18336+00:00
-- url     : https://prove2.me/theorems/73329e32-3d17-4ecc-8baa-fb76dadc77bb
-- title:
--   P2 M Formalism Main Notions Wach Coordinates Br mem Z1 D  480100e2035b: P2 M Formalism Main Notions Wach Coordinates Br mem Z1 D  480100e2035b
-- statement:
--   The P2 M Formalism Main Notions Wach Coordinates Br mem Z1 D  480100e2035b construction uses the P2 M Formalism Main Notions Wach Coordinates Br mem Z1 D  480100e2035b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CoordHomMapTrace.lean#L280-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CoordHomMapTrace.lean#L280-L294

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
variable {W}
variable (W)
attribute [instance] Coord.acg Coord.mod
variable {W}
variable {I : BaseId W} {T : LocLat G Qp LL O}
variable [NeZero n]

theorem P2M_Formalism_MainNotions_WachCoordinates_Br_mem_Z1D__480100e2035b (a b : W.DD T) : (a, b) ∈ W.wachCocyclesDelta T ↔
    W.γD T W.gamK a - a = W.φD T b - b ∧ (∀ δ ∈ W.DelF, W.γD T δ a = a) ∧
      ∀ δ ∈ W.DelF, W.γD T δ b = b := by sorry

alias «Formalism».«MainNotions».«WachCoordinates».«Br».«mem_Z1DΔ» := P2M_Formalism_MainNotions_WachCoordinates_Br_mem_Z1D__480100e2035b

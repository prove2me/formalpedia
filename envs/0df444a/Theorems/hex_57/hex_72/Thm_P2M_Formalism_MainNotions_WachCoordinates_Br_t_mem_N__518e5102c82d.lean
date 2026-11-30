-- Prove2me | Theorems.hex_57.hex_72.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_t_mem_N__518e5102c82d
-- name    : P2M_Formalism_MainNotions_WachCoordinates_Br_t_mem_N__518e5102c82d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:03:57.927266+00:00
-- url     : https://prove2.me/theorems/5772fa9a-4297-5fac-b4d3-acd287848663
-- title:
--   P2 M Formalism Main Notions Wach Coordinates Br t mem N  518e5102c82d: P2 M Formalism Main Notions Wach Coordinates Br t mem N  518e5102c82d
-- statement:
--   The P2 M Formalism Main Notions Wach Coordinates Br t mem N  518e5102c82d construction uses the P2 M Formalism Main Notions Wach Coordinates Br t mem N  518e5102c82d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondComparisonInCoordinates.lean#L60-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondComparisonInCoordinates.lean#L60-L61

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e0.hex_8d.Def_Lemmata_FirstBlockLemmaI_Imports
import Definitions.hex_0b.hex_aa.Def_Lemmata_GeneralBFactRightForm_Imports
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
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
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {I : BaseId W} {T : LocLat G Qp LL O}

theorem P2M_Formalism_MainNotions_WachCoordinates_Br_t_mem_N__518e5102c82d (C : Coord W I T) (i : ZMod n) {x : C.V} (hx : x ∈ (latOf C).N i) :
    C.t i x ∈ W.NΔ T := by sorry

alias «Formalism».«MainNotions».«WachCoordinates».«Br».«t_mem_NΔ» := P2M_Formalism_MainNotions_WachCoordinates_Br_t_mem_N__518e5102c82d

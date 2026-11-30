-- Prove2me | Theorems.hex_bf.hex_a9.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br__span_le_e527517ff579
-- name    : P2M_Formalism_MainNotions_WachCoordinates_Br__span_le_e527517ff579
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:06:52.887754+00:00
-- url     : https://prove2.me/theorems/bfa9ed32-c8a9-5af7-b7ea-c73111336e36
-- title:
--   P2 M Formalism Main Notions Wach Coordinates Br  span le e527517ff579: P2 M Formalism Main Notions Wach Coordinates Br  span le e527517ff579
-- statement:
--   The P2 M Formalism Main Notions Wach Coordinates Br  span le e527517ff579 construction uses the P2 M Formalism Main Notions Wach Coordinates Br  span le e527517ff579 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondComparisonInCoordinates.lean#L200-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondComparisonInCoordinates.lean#L200-L212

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

theorem P2M_Formalism_MainNotions_WachCoordinates_Br__span_le_e527517ff579 {r : ℕ} (b : Fin r → W.DD T)
    (hb : ∀ x ∈ W.N T, ∃ a : Fin r → LetA O n, x = ∑ j, a j • b j) (i : ZMod n) :
    Formalism.MainNotions.DeltaInvariantLattices.φspan W T (W.Nl T (i - 1)) ≤
      Submodule.span (LetA O n) (Set.range fun j => W.φD T ((letE (i - 1) : LetA O n) • b j)) := by sorry

alias «Formalism».«MainNotions».«WachCoordinates».«Br».«φspan_le» := P2M_Formalism_MainNotions_WachCoordinates_Br__span_le_e527517ff579

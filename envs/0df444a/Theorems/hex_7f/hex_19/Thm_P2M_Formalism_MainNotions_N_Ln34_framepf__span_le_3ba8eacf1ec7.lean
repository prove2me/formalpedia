-- Prove2me | Theorems.hex_7f.hex_19.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf__span_le_3ba8eacf1ec7
-- name    : P2M_Formalism_MainNotions_N_Ln34_framepf__span_le_3ba8eacf1ec7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:08:13.143623+00:00
-- url     : https://prove2.me/theorems/7f19aa2a-5050-5efe-bc9c-169b5e2ee6bd
-- title:
--   P2 M Formalism Main Notions N Ln34 framepf  span le 3ba8eacf1ec7: P2 M Formalism Main Notions N Ln34 framepf  span le 3ba8eacf1ec7
-- statement:
--   The P2 M Formalism Main Notions N Ln34 framepf  span le 3ba8eacf1ec7 construction uses the P2 M Formalism Main Notions N Ln34 framepf  span le 3ba8eacf1ec7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfPhi.lean#L127-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfPhi.lean#L127-L129

import Definitions.hex_4e.hex_f4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfDict
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8b.hex_4f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {T : LocLat G Qp LL O} (Bs : FramepfBas W T)

theorem P2M_Formalism_MainNotions_N_Ln34_framepf__span_le_3ba8eacf1ec7 (i : ZMod n) : Formalism.MainNotions.DeltaInvariantLattices.φspan W T (W.Nl T i) ≤
    Submodule.span (LetA O n) (W.φD T '' (W.N T : Set (W.DD T))) := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«framepf_φspan_le» := P2M_Formalism_MainNotions_N_Ln34_framepf__span_le_3ba8eacf1ec7

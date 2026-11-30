-- Prove2me | Theorems.hex_a4.hex_04.Thm_P2M_Formalism_MainNotions_N_Ln34_UniversalFiltration_N____5fb6af1df228
-- name    : P2M_Formalism_MainNotions_N_Ln34_UniversalFiltration_N____5fb6af1df228
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:32:46.315258+00:00
-- url     : https://prove2.me/theorems/a404103f-f6ea-57e7-85fd-abc61bc51e87
-- title:
--   P2 M Formalism Main Notions N Ln34 Universal Filtration N    5fb6af1df228: P2 M Formalism Main Notions N Ln34 Universal Filtration N    5fb6af1df228
-- statement:
--   The P2 M Formalism Main Notions N Ln34 Universal Filtration N    5fb6af1df228 construction uses the P2 M Formalism Main Notions N Ln34 Universal Filtration N    5fb6af1df228 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SpanLeRange.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SpanLeRange.lean#L21-L22

import Definitions.hex_c7.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LVSmulA
import Definitions.hex_cf.hex_02.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SpanLeRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalFiltration
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.ModelFPf
open scoped TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (c : ZMod n) (ζ : LL)

theorem P2M_Formalism_MainNotions_N_Ln34_UniversalFiltration_N____5fb6af1df228 (x : W.DD T) (hx : x ∈ W.N T) : ∃ k : ℕ, W.Q ^ k • W.φD T x ∈ W.N T := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«UniversalFiltration».«N_φ'» := P2M_Formalism_MainNotions_N_Ln34_UniversalFiltration_N____5fb6af1df228

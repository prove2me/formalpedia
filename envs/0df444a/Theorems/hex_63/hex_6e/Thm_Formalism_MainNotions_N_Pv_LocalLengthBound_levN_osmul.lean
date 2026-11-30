-- Prove2me | Theorems.hex_63.hex_6e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_levN_osmul
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.levN_osmul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:45:17.442029+00:00
-- url     : https://prove2.me/theorems/636e3360-c763-5cf5-ba85-f5c902bcd55b
-- title:
--   Local Length Bound: lev N osmul
-- statement:
--   The Local Length Bound construction uses the lev N osmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/LevNOsmul.lean#L24-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/LevNOsmul.lean#L24-L39

import Definitions.hex_30.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemOfExp
import Definitions.hex_6d.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_PchainDN
import Definitions.hex_cc.hex_60.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_NDlCoords
import Definitions.hex_a4.hex_02.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LevNOsmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.levN_osmul (c : ZMod n) (ζ : LL) (o : O) (x : ↥(W.N T)) :
    W.levN T c ζ (o • x) = algebraMap O LL o • W.levN T c ζ x := by sorry

-- Prove2me | Theorems.hex_4e.hex_c1.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_span_cong
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT.span_cong
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:22:54.149797+00:00
-- url     : https://prove2.me/theorems/4ec15238-2007-55cd-8005-4829450f9b13
-- title:
--   ZT: span cong
-- statement:
--   The ZT construction uses the span cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingHypothesesOfCrystalline.lean#L632-L653
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingHypothesesOfCrystalline.lean#L632-L653

import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_79.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingHypothesesOfCrystalline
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open Formalism.MainNotions.CrystallineLiftingInputs (DL InPN pullJ fMX TCase IsTrunc InI IsSer IsRem eY PolesFin TTool2 THor)
open Formalism.MainNotions.LiftingTheory (qp pk CaseA)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {W} {T : LocLat G Qp LL O} (hR9 : R9 W T) {i : ZMod n} {j X σ r : ℕ}
  (hc1 : ∀ w, InI W T i w → ∃ z, IsTrunc W T i j 1 X σ w z)
  (hc4 : ∀ (a a' : O) (w w' z z' z'' : W.DD T), InI W T i w → InI W T i w' → IsTrunc W T i j 1 X σ w z →
    IsTrunc W T i j 1 X σ w' z' → IsTrunc W T i j 1 X σ (a • w + a' • w') z'' →
      ∃ p ∈ pullJ W T i j, z'' - (a • z + a' • z') = fMX W 1 X • p)
  (hc5 : ∀ w z, InI W T i w → InPN W T 1 w → IsTrunc W T i j 1 X σ w z → ∃ p ∈ pullJ W T i j, z = fMX W 1 X • p)
  {e : Fin r → W.DD T} (he1 : ∀ k, e k ∈ W.N T ∧ DL W T i (e k)) (z : Fin r → W.DD T)
  (hz : ∀ k, IsTrunc W T i j 1 X σ (e k) (z k))
include hR9 hc1 hc4 hc5 he1 hz

theorem Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT.span_cong (hB : ∀ x ∈ W.N T, DL W T i x → ∃! a : Fin r → PowerSeries O, x = ∑ k, at0 W (a k) • e k)
    {x : W.DD T} (hx : x ∈ Submodule.span (LetA O n) {z | ∃ w, w ∈ W.N T ∧ InI W T i w ∧ IsTrunc W T i j 1 X σ w z}) :
    ∃ a : Fin r → LetA O n, ∃ p ∈ pullJ W T i j, x - ∑ k, a k • z k = fMX W 1 X • p := by sorry

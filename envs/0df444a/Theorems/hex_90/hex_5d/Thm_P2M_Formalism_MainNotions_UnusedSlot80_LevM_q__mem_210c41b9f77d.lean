-- Prove2me | Theorems.hex_90.hex_5d.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LevM_q__mem_210c41b9f77d
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_LevM_q__mem_210c41b9f77d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:39:24.848138+00:00
-- url     : https://prove2.me/theorems/905d43a3-0825-532d-af84-748f078ac4c0
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Lev M q  mem 210c41b9f77d: P2 M Formalism Main Notions Unused Slot80 Lev M q  mem 210c41b9f77d
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Lev M q  mem 210c41b9f77d construction uses the P2 M Formalism Main Notions Unused Slot80 Lev M q  mem 210c41b9f77d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelSeriesFirstFactorOrderOne.lean#L213-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelSeriesFirstFactorOrderOne.lean#L213-L237

import Definitions.hex_91.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
import Definitions.hex_59.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfLevelZeroParts
import Definitions.hex_67.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelSeriesFirstFactorOrderOne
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevM
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} {W : LocWach PD LL O v n}
variable {levB : ∀ T : LocLat G Qp LL O, ZMod n → LL → ↥(W.N T) →+ (ℤ → T.V ⊗[Qp] B)}
variable [IsDomain O]

theorem P2M_Formalism_MainNotions_UnusedSlot80_LevM_q__mem_210c41b9f77d [NeZero n] (C : Formalism.MainNotions.UnusedSlot80.LevC.Ctx W) (A : ArcP n) (hA : A.OK) (c' : ZMod n)
    (hc' : c' ∈ A.cuts) (T : LocLat G Qp LL O) (hT : Win W A T) (e : ℕ) (y : W.DD T)
    (hy : Formalism.MainNotions.LiftingTheory.InNΔi W T c' y) :
    W.q ^ A.Hs (c' + ((e + 1 : ℕ) : ZMod n)) (e + 1) 0 •
      W.φD T (abelian₂ W A (c' + (e : ZMod n)) e • ((W.φD T) ^ e) y) ∈ W.N T := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«LevM».«qφ_mem» := P2M_Formalism_MainNotions_UnusedSlot80_LevM_q__mem_210c41b9f77d

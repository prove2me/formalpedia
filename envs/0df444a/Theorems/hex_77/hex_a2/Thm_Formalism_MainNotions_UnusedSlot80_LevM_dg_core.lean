-- Prove2me | Theorems.hex_77.hex_a2.Thm_Formalism_MainNotions_UnusedSlot80_LevM_dg_core
-- name    : Formalism.MainNotions.UnusedSlot80.LevM.dg_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:39:20.911754+00:00
-- url     : https://prove2.me/theorems/77a2c5a0-97fd-5d0b-8f5e-9f8fad6ead33
-- title:
--   Lev M: dg core
-- statement:
--   The Lev M construction uses the dg core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelSeriesFirstFactorOrderOne.lean#L167-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelSeriesFirstFactorOrderOne.lean#L167-L205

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
variable {V : Type} [AddCommGroup V] [Module LL V]

theorem Formalism.MainNotions.UnusedSlot80.LevM.dg_core {Fil : ℤ → Submodule LL V} (hF : Antitone Fil) {d I : ℕ} (G : Fin d → PowerSeries LL)
    (vv : Fin d → V) (cc : Fin I → Fin d → LL) (Nser : Fin I → PowerSeries LL) (α : Fin I → ℤ) (D0 : ℕ)
    (uD : PowerSeries LL) (huD : PowerSeries.constantCoeff uD ≠ 0) (lam0 : LL) (hlam0 : lam0 ≠ 0) (s : ℤ)
    (hid : ∀ j, PowerSeries.C lam0 * (PowerSeries.X ^ D0 * uD) * G j =
      ∑ i, PowerSeries.C (cc i j) * Nser i)
    (E : Fin I → ℕ) (hE : ∀ i, (E i : ℤ) = s + D0 + α i)
    (hdvd : ∀ i, (PowerSeries.X : PowerSeries LL) ^ E i ∣ Nser i)
    (hfil : ∀ i, ∑ j, cc i j • vv j ∈ Fil (-α i)) :
    Dg Fil s (fun k => ∑ j, smulS (G j) (fun k : ℤ => if k = 0 then vv j else 0) k) := by sorry

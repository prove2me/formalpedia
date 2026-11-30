-- Prove2me | Theorems.hex_82.hex_9b.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_kernel_rank_bound
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.kernel_rank_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:37:10.389707+00:00
-- url     : https://prove2.me/theorems/829b4459-031d-54e2-aba4-d00fdbfcc433
-- title:
--   Local Length Bound: kernel rank bound
-- statement:
--   The Local Length Bound construction uses the kernel rank bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/IdempotentMemInvariantsLetter.lean#L893-L1132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/IdempotentMemInvariantsLetter.lean#L893-L1132

import Mathlib
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_ff.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLevEq
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_1e.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_GammaLevelsExpansion
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_H2Bound
import Definitions.hex_b1.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentMemInvariantsLetter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.WachCoordinates Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n) [IsDomain O]

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.kernel_rank_bound [NeZero n] (hT2 : Formalism.MainNotions.CrystallineLiftingInputs.TTool2 W) (hTH : Formalism.MainNotions.CrystallineLiftingInputs.THor W)
    (h4 : Formalism.MainNotions.WachCoordinates.LevelMapHodgeFiltration W) (hN : GamN W) (hA' : GamA W)
    (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (hCA : Formalism.MainNotions.LiftingTheory.CaseA W) (hl : 11 ≤ PD.p)
    (hΔ : IsUnit ((W.DelF.card : ℕ) : O))
    (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (hmod : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T W.π₀)
    (Mi hi : ZMod n → ℕ) (hp5 : Formalism.MainNotions.DeltaInvariantLattices.p5 W T Mi hi)
    (c : ZMod n) (ζ : LL) (hζ : IsPrimitiveRoot ζ PD.p)
    (η bb X₀ σ : ℕ) (hTC : Formalism.MainNotions.CrystallineLiftingInputs.TCase PD.p 2 1 X₀ σ) (hX1 : bb + η ≤ X₀) (hX2 : bb + Mi c ≤ X₀ + 1)
    (w : W.DD T) (hwD : Formalism.MainNotions.CrystallineLiftingInputs.DL W T c w)
    (hw : Formalism.MainNotions.LiftingTheory.qp W ^ η • w ∈ Formalism.MainNotions.CrystallineLiftingInputs.pullJ W T (c - 1) 1)
    (K : ℕ) (hK : W.Q ^ K • w ∈ W.N T) (dd : ℤ → T.V ⊗[Qp] BdR) (hdd : ∃ m, LB m dd)
    (u : PowerSeries LL) (hu : W.lev c ζ W.q = X * u) (hu0 : constantCoeff u ≠ 0)
    (hexp : W.levN T c ζ ⟨W.Q ^ K • w, hK⟩ = smulS ((X * u) ^ K) dd)
    (hddF : ∀ s < (bb : ℤ), s ≠ 0 → dd s ∈ Formalism.MainNotions.WachCoordinates.FilLev W T c 0 (-(η : ℤ))) :
    ∃ (N : ℕ) (ak : Fin N → LetA O n) (wk : Fin N → W.DD T), (∀ k, ak k ∈ W.AΔ) ∧
      (∀ k, wk k ∈ Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1)) ∧
      ∀ R : ℕ, R < bb + η →
        ((PD.p : LL) ^ σ * coeff R (W.lev c ζ (Formalism.MainNotions.LiftingTheory.pk W 1 ^ hi (c - 1) * Formalism.MainNotions.LiftingTheory.qp W ^ η))) •
            dd 0 - ∑ k, coeff R (W.lev c ζ (ak k)) •
              ιV PD (LL := LL) (V := T.V) (φVB PD (LL := LL) (V := T.V)
                (φVB PD (LL := LL) (V := T.V) (Formalism.MainNotions.ArcLiftingSetup.cmpD W T (wk k)))) ∈
          Formalism.MainNotions.WachCoordinates.FilLev W T c 0 (-(η : ℤ)) := by sorry

-- Prove2me | Theorems.hex_61.hex_94.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_expH
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.Tools.expH
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:26:27.402193+00:00
-- url     : https://prove2.me/theorems/6194f023-3444-419e-ad03-a6dd43266612
-- title:
--   Tools: exp H
-- statement:
--   The Tools construction uses the exp H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowerCongruenceOfAdmitted.lean#L378-L429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowerCongruenceOfAdmitted.lean#L378-L429

import Mathlib
import Definitions.hex_fa.hex_a2.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfFrobeniusHyps
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_06.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMulVBFilCris
import Definitions.hex_d5.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowerCongruenceOfAdmitted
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
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.Tools
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    {W : LocWach PD LL O v n}
    {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O] [Algebra Zl Ai]
    {RW : Type} [CommRing RW] [Algebra O RW] {inclR : (O ⊗[Zl] Ai) →ₐ[O] RW} {φR : RW →ₐ[O] RW}
    {gR : G → (RW →ₐ[O] RW)} {πA : O ⊗[Zl] Ai} {E : EtTie W (O ⊗[Zl] Ai) RW inclR φR gR πA}
    {ιdR : Ai →+* BdR} {p1 : Ai} {tS zS : BdR}
open Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.SatW
variable (C : CmpTie W E ιdR p1 tS zS)

theorem Formalism.MainNotions.CrystallineLiftingInputs.Tools.expH (hA : Formalism.MainNotions.LiftingTheory.CaseA W) (hR : RingA W) (hinj : Function.Injective (algebraMap O LL))
    (hχ : ∀ N : ℕ, 0 < N → (((W.χΓ W.gam) ^ N : Oˣ) : O) ≠ 1)
    {Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop} {T : LocLat G Qp LL O} (h4 : Formalism.MainNotions.DeltaInvariantLattices.p4 W Pt T)
    (hT : IsCrys PD T.ρ) (i : ZMod n) (K : ℕ) (w : W.DD T) (hw : w ∈ W.N T)
    (hDL : (letE i : LetA O n) • w = w) (cc : ℕ → W.DD T) (hc0 : cc 0 = 0) (hcc : ∀ y, cc y ∈ W.N T)
    (J : ℕ) (e : ℕ → ℕ) (h : W.DD T)
    (hh : h = ((PD.p : ℕ) : LetA O n) ^ J • w -
      ∑ y ∈ Finset.range K, ((PD.p : ℕ) : LetA O n) ^ (J - e y) • (W.π₀ ^ y • cc y))
    (hhN : h ∈ W.N T) (ν : W.DD T) (hν : ν ∈ W.N T) (hγh : W.γ T h - h = W.π₀ ^ K • ν) :
    LB 0 (C.levB T i 1 ⟨h, hhN⟩) ∧
      (∀ k : ℤ, 0 < k → k < ((PD.p - 1) * K : ℕ) → C.levB T i 1 ⟨h, hhN⟩ k = 0) ∧
      C.levB T i 1 ⟨h, hhN⟩ 0 = (PD.p : LL) ^ J • W.cmp T ⟨w, hw⟩ := by sorry

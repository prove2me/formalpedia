-- Prove2me | Theorems.hex_76.hex_88.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools_step__a36e40949a55
-- name    : P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools_step__a36e40949a55
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:19:37.508114+00:00
-- url     : https://prove2.me/theorems/7688331a-ad4d-4315-bccf-85e3e9f96c80
-- title:
--   P2 M Formalism Main Notions Crystalline Lifting Inputs Tools step  a36e40949a55: P2 M Formalism Main Notions Crystalline Lifting Inputs Tools step  a36e40949a55
-- statement:
--   The P2 M Formalism Main Notions Crystalline Lifting Inputs Tools step  a36e40949a55 construction uses the P2 M Formalism Main Notions Crystalline Lifting Inputs Tools step  a36e40949a55 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowerCongruenceOfAdmitted.lean#L148-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowerCongruenceOfAdmitted.lean#L148-L172

import Mathlib
import Definitions.hex_fa.hex_a2.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfFrobeniusHyps
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_06.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMulVBFilCris
import Definitions.hex_d5.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowerCongruenceOfAdmitted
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

theorem P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools_step__a36e40949a55 {T : LocLat G Qp LL O} (hT : IsCrys PD T.ρ) (i' : ZMod n) (ζ : LL) (hζ1 : ζ ^ PD.p = 1)
    (hζr : ∃ j : ℕ, IsPrimitiveRoot ζ (PD.p ^ j)) (hQ : W.lev (i' + 1) ζ W.Q ≠ 0)
    (hp : (PD.p : LL) ≠ 0) (y : W.DD T) (b : LetA O n) (hy : b • y ∈ W.N T) {m : ℤ}
    (d : ℤ → T.V ⊗[Qp] B) (hd : LB m d)
    (hE : C.levB T i' 1 ⟨b • y, hy⟩ = smulS (W.lev i' 1 b) d) (hb : W.lev i' 1 b ≠ 0) :
    ∃ (b' : LetA O n) (hb' : b' • W.φD T y ∈ W.N T), W.lev (i' + 1) ζ b' ≠ 0 ∧
      C.levB T (i' + 1) ζ ⟨_, hb'⟩ = smulS (W.lev (i' + 1) ζ b') (PhiSeq PD T d) := by sorry

alias «Formalism».«MainNotions».«CrystallineLiftingInputs».«Tools».«stepφ» := P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools_step__a36e40949a55

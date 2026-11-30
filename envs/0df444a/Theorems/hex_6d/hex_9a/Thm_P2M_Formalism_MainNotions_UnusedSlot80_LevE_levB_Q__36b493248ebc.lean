-- Prove2me | Theorems.hex_6d.hex_9a.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LevE_levB_Q__36b493248ebc
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_LevE_levB_Q__36b493248ebc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:32:44.191134+00:00
-- url     : https://prove2.me/theorems/6d9a9cfa-5b9c-5d66-92c9-dbf8d340bebc
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Lev E lev B Q  36b493248ebc: P2 M Formalism Main Notions Unused Slot80 Lev E lev B Q  36b493248ebc
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Lev E lev B Q  36b493248ebc construction uses the P2 M Formalism Main Notions Unused Slot80 Lev E lev B Q  36b493248ebc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelOneUniformizerCoeffVanish.lean#L197-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelOneUniformizerCoeffVanish.lean#L197-L214

import Definitions.hex_aa.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MembershipCriterionOfLevelZero
import Definitions.hex_30.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemOfExp
import Definitions.hex_91.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevE
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
    (levB : ∀ T : LocLat G Qp LL O, ZMod n → LL → ↥(W.N T) →+ (ℤ → T.V ⊗[Qp] B))
variable {W levB}

theorem P2M_Formalism_MainNotions_UnusedSlot80_LevE_levB_Q__36b493248ebc (Ti : Comparison₂ W levB) (hs : W.s = 1) (T : LocLat G Qp LL O) (hTc : IsCrys PD T.ρ) (i : ZMod n)
    (ζ : LL) (hζ : ∃ j : ℕ, IsPrimitiveRoot ζ (PD.p ^ j)) (z : ↥(W.N T)) (m : ℕ)
    (hz : W.q ^ m • W.φD T (z : W.DD T) ∈ W.N T) :
    levB T i ζ ⟨W.q ^ m • W.φD T (z : W.DD T), hz⟩ =
      smulS (W.lev i ζ (W.q ^ m)) (resc (PD.p : LL)
        (fun k => Formalism.WeaklyAdmissibleFiltrations.φVB PD (LL := LL) (V := T.V) (levB T (i - 1) (ζ ^ PD.p) z k))) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«LevE».«levB_Qφ» := P2M_Formalism_MainNotions_UnusedSlot80_LevE_levB_Q__36b493248ebc

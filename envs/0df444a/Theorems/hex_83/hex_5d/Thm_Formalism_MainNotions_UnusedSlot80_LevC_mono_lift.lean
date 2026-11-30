-- Prove2me | Theorems.hex_83.hex_5d.Thm_Formalism_MainNotions_UnusedSlot80_LevC_mono_lift
-- name    : Formalism.MainNotions.UnusedSlot80.LevC.mono_lift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:03:24.908796+00:00
-- url     : https://prove2.me/theorems/835d7380-c405-57f2-96fd-b1f60fd92540
-- title:
--   Lev C: mono lift
-- statement:
--   The Lev C construction uses the mono lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ProdPsUnitE.lean#L41-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ProdPsUnitE.lean#L41-L116

import Definitions.hex_d6.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemOfSecEq
import Definitions.hex_66.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdPsUnitE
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
open Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.PhiPowers
variable [IsDomain O] [NeZero n]

theorem Formalism.MainNotions.UnusedSlot80.LevC.mono_lift (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (A : ArcP n) (a : ZMod n) (e : ℕ) (α : ℕ → ℤ)
    (g : W.EE) (hg : InId W (a + 1) (e + 1) α g)
    (hα : ∀ s, s < e → -(A.Hs a e s : ℤ) ≤ α (s + 1)) (N H : ℕ) (hN : H + (-(α 0)).toNat ≤ N)
    {s₁ : LetA O n} (hs₁ : s₁ ∈ W.AΔ) :
    ∃ vv ∈ W.AΔ, ∃ g' : W.EE,
      algebraMap (LetA O n) W.EE (ps W 0 ^ N * s₁) * g =
        algebraMap (LetA O n) W.EE (ps W 0 ^ H * vv) * W.φE g' ∧
      InId W a e (fun s => α (s + 1)) g' ∧ InFr W a 1 (abelian₂ W A a e) g' := by sorry

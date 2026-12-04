-- Prove2me | Theorems.hex_66.hex_3b.Thm_Formalism_MainNotions_UnusedSlot80_LevC_repVV_sum
-- name    : Formalism.MainNotions.UnusedSlot80.LevC.repVV_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:11:20.171462+00:00
-- url     : https://prove2.me/theorems/663bfeae-a079-5c8a-987c-73e01767c85e
-- title:
--   Lev C: rep VV sum
-- statement:
--   The Lev C construction uses the rep VV sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecCritZero.lean#L34-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecCritZero.lean#L34-L48

import Definitions.hex_66.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdPsUnitE
import Definitions.hex_b5.hex_93.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecCritZero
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
variable {W}

theorem Formalism.MainNotions.UnusedSlot80.LevC.repVV_sum (C : Ctx W) (A : ArcP n) (c' : ZMod n) (e : ℕ) (T : LocLat G Qp LL O) (hTc : IsCrys PD T.ρ)
    {d : ℕ} (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL) (hb : IsHor W T c' b sol) (Λ : LetA O n)
    {ι : Type} (s : Finset ι) (z : ι → W.DD T) (F : ι → Fin d → W.EE)
    (h : ∀ j ∈ s, RepVV W T c' e (A.M PD.p) Λ b sol (z j) (F j)) :
    RepVV W T c' e (A.M PD.p) Λ b sol (∑ j ∈ s, z j) (fun m => ∑ j ∈ s, F j m) := by sorry

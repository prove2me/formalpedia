-- Prove2me | Theorems.hex_d4.hex_57.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LevC_frame_inv_poly__53addb36f012
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_LevC_frame_inv_poly__53addb36f012
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:52:20.387907+00:00
-- url     : https://prove2.me/theorems/d45743e2-69a7-45ff-b1ac-d5f6a1eea6ea
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Lev C frame inv poly  53addb36f012: P2 M Formalism Main Notions Unused Slot80 Lev C frame inv poly  53addb36f012
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Lev C frame inv poly  53addb36f012 construction uses the P2 M Formalism Main Notions Unused Slot80 Lev C frame inv poly  53addb36f012 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrameInvPoly.lean#L65-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrameInvPoly.lean#L65-L141

import Definitions.hex_14.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IndepStep
import Definitions.hex_39.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrameInvPoly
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
omit [NeZero n]

theorem P2M_Formalism_MainNotions_UnusedSlot80_LevC_frame_inv_poly__53addb36f012 (hinj : Function.Injective (algebraMap O LL)) {d : ℕ}
    (sol : Fin d → ℕ → Fin d → LL) (hsol0 : ∀ k, sol k 0 = Pi.single k 1) (M κ : ℕ)
    (yy : Fin d → ℕ → Fin d → O) (hyy : ∀ k, ∀ r < M, ∀ m, algebraMap O LL (yy k r m) = (PD.p : LL) ^ κ * sol k r m)
    (zz : ℕ → Fin d → Fin d → O)
    (hzz : ∀ r < M, ∀ k m, algebraMap O LL (zz r k m) = (PD.p : LL) ^ κ *
      PowerSeries.coeff r ((Matrix.of fun m' k' => PowerSeries.mk fun r' => sol k' r' m' :
        Matrix (Fin d) (Fin d) (PowerSeries LL))⁻¹ k m))
    {R : Type} [CommRing R] [Algebra O R] (Y : R) (k k' : Fin d) :
    ∃ ρ : Polynomial O, ∑ m, (∑ r ∈ Finset.range M, algebraMap O R (zz r k m) * Y ^ r) *
        (∑ r ∈ Finset.range M, algebraMap O R (yy k' r m) * Y ^ r) =
      algebraMap O R (((PD.p : ℕ) : O) ^ (2 * κ) * if k = k' then 1 else 0) + Y ^ M * Polynomial.aeval Y ρ := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«LevC».«frame_inv_poly'» := P2M_Formalism_MainNotions_UnusedSlot80_LevC_frame_inv_poly__53addb36f012

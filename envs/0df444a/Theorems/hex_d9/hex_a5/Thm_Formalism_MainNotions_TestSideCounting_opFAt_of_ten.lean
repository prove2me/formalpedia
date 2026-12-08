-- Prove2me | Theorems.hex_d9.hex_a5.Thm_Formalism_MainNotions_TestSideCounting_opFAt_of_ten
-- name    : Formalism.MainNotions.TestSideCounting.opFAt_of_ten
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:12:17.499668+00:00
-- url     : https://prove2.me/theorems/d9a5ecc0-a2b4-53bd-bd8c-c7628a3b0ff1
-- title:
--   Test Side Counting: op FAt of ten
-- statement:
--   The Test Side Counting construction uses the op FAt of ten property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FirstWeightLeConductor.lean#L82-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FirstWeightLeConductor.lean#L82-L156

import Definitions.hex_23.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_JetMatrixAlgebra
import Definitions.hex_17.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_WspanLeOpCl
import Definitions.hex_c4.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockRAddRight
import Definitions.hex_4b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FirstWeightLeConductor
import Theorems.hex_0f.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_kp_lamAt_antitone
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14
open Formalism.L2.G.Model (Th0 Lin Aa kapR kap thF)
open Formalism.L2.G.Model.TS (fockR)
open Formalism.MainNotions.G.LatticeSystems (la_tw la_tw_det kp_lamAt_antitone)
set_option maxHeartbeats 800000

theorem Formalism.MainNotions.TestSideCounting.opFAt_of_ten (hT : TenOp) {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf] [CharZero Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O} (hS : HidaSetting p n' W Qq O Kf ι σ j w) {m : ℕ} (hm : 1 ≤ m)
    (TT : Finset (Fin n')) (d : Fin n' → ℕ) (rest : Fin n' → Fin (m + 1) → ℤ) (hd : IsDominant rest) (c0 : ℕ)
    (h0 : ∀ t ∈ TT, nuOf (lamAt rest t) 0 ≤ c0) (h1 : ∀ t, t ∉ TT → nuOf (lamAt rest t) = 0)
    (hmat : Matrix (Fin (m + 1)) (Fin (m + 1)) Qq) (hh : IsUnit hmat.det)
    (Θ : ↥((Pol (KK O) (ι := Fin n') (m + 1) d).restrictScalars O) ≃ₗ[O] ↥(Vsp Kf (flW (m := m) d)))
    (hΘ : IsTrueTheta hS d (flW d) (vecE n') hmat Θ) : OpFAt TT d rest c0 Θ := by sorry

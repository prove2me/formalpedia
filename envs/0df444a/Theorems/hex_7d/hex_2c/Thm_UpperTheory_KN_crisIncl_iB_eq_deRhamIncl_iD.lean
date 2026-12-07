-- Prove2me | Theorems.hex_7d.hex_2c.Thm_UpperTheory_KN_crisIncl_iB_eq_deRhamIncl_iD
-- name    : UpperTheory.KN.crisIncl_iB_eq_deRhamIncl_iD
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:31:22.77703+00:00
-- url     : https://prove2.me/theorems/7d2c1a46-c8ad-5c26-affc-b95da23dff7b
-- title:
--   KN: cris Incl i B eq de Rham Incl i D
-- statement:
--   The KN construction uses the cris Incl i B eq de Rham Incl i D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/CrisInclIBEqDeRhamInclID.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/CrisInclIBEqDeRhamInclID.lean#L13-L26

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
import Definitions.hex_70.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BdRpToBdR
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImageDeRhamEqEisensteinPowMulOfComponents
import Definitions.hex_b7.hex_4e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_CrisInclIBEqDeRhamInclID
import Theorems.hex_77.hex_e7.Thm_GlobalTheory_BK_Rot_invL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory.BKGal.HatVal
open scoped GlobalTheory.BKGal.HatVal
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

theorem UpperTheory.KN.crisIncl_iB_eq_deRhamIncl_iD :
    ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] [TameDescentExponentData K l e a] [CompleteSpace K] (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e) (C : GlobalTheory.MemLoc.Core l) (f : ZMod a → invL l (S O K e)),
    iotaO O C (ϖ.iB t K f) = dRO l O (ϖ.iD t K (fun τ => GlobalTheory.GalStep.hatR O (f τ : K⟦X⟧))) := by sorry

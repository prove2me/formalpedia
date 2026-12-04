-- Prove2me | Theorems.hex_65.hex_26.Thm_P2M_GlobalTheory_BKOrth_pairT__VB_262759047161
-- name    : P2M_GlobalTheory_BKOrth_pairT__VB_262759047161
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:13:17.846859+00:00
-- url     : https://prove2.me/theorems/652688ba-92f6-5266-ab35-156d49385ba0
-- title:
--   P2 M Global Theory BKOrth pair T  VB 262759047161: P2 M Global Theory BKOrth pair T  VB 262759047161
-- statement:
--   The P2 M Global Theory BKOrth pair T  VB 262759047161 construction uses the P2 M Global Theory BKOrth pair T  VB 262759047161 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CupProductFiniteClassesCoboundary.lean#L104-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CupProductFiniteClassesCoboundary.lean#L104-L115

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_c1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCoboundaryLift
import Definitions.hex_f4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorFundamentalExactSequenceCrystalline
import Definitions.hex_8b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContCoreTied
import Definitions.hex_7d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CupProductFiniteClassesCoboundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.BKOrth
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    {V' : Type} [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']

theorem P2M_GlobalTheory_BKOrth_pairT__VB_262759047161 (P : V →ₗ[LL] V' →ₗ[LL] LL) (x : V ⊗[Qp] B) (y : V' ⊗[Qp] B) :
    φVB PD (LL := LL) (V := LL) (pairT B P x y) =
      pairT B P (φVB PD (LL := LL) (V := V) x) (φVB PD (LL := LL) (V := V') y) := by sorry

alias «GlobalTheory».«BKOrth».«pairT_φVB» := P2M_GlobalTheory_BKOrth_pairT__VB_262759047161

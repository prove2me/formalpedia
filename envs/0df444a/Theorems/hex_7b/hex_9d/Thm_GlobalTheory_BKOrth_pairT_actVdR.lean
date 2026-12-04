-- Prove2me | Theorems.hex_7b.hex_9d.Thm_GlobalTheory_BKOrth_pairT_actVdR
-- name    : GlobalTheory.BKOrth.pairT_actVdR
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:14:05.754104+00:00
-- url     : https://prove2.me/theorems/7b9d08fa-34d0-5640-90ed-e4725ccc7b8c
-- title:
--   BKOrth: pair T act Vd R
-- statement:
--   The BKOrth construction uses the pair T act Vd R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CupProductFiniteClassesCoboundary.lean#L88-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CupProductFiniteClassesCoboundary.lean#L88-L102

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

theorem GlobalTheory.BKOrth.pairT_actVdR (ρ : Representation LL G V) (ρ' : Representation LL G V')
    (P : V →ₗ[LL] V' →ₗ[LL] LL)
    (hP : ∀ g x y, P (ρ g x) (ρ' g y) = ((cycLL PD LL g : LLˣ) : LL) * P x y) (g : G)
    (x : V ⊗[Qp] BdR) (y : V' ⊗[Qp] BdR) :
    pairT BdR P (actVdR PD ρ g x) (actVdR PD ρ' g y) =
      actVdR PD (charRep (cycLL PD LL)) g (pairT BdR P x y) := by sorry

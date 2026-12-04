-- Prove2me | Theorems.hex_a8.hex_9c.Thm_P2M_GlobalTheory_FundDel_actVB_tmul__a0518fb1b5c1
-- name    : P2M_GlobalTheory_FundDel_actVB_tmul__a0518fb1b5c1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:51:30.498276+00:00
-- url     : https://prove2.me/theorems/a89ca6f7-9ef7-57aa-884e-6a2a7976d907
-- title:
--   P2 M Global Theory Fund Del act VB tmul  a0518fb1b5c1: P2 M Global Theory Fund Del act VB tmul  a0518fb1b5c1
-- statement:
--   The P2 M Global Theory Fund Del act VB tmul  a0518fb1b5c1 construction uses the P2 M Global Theory Fund Del act VB tmul  a0518fb1b5c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBlochKatoCocycleOfCrysDeRhamPair.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBlochKatoCocycleOfCrysDeRhamPair.lean#L25-L26

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_f4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorFundamentalExactSequenceCrystalline
import Definitions.hex_8b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContCoreTied
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBlochKatoCocycleOfCrysDeRhamPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.FundDel
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)

theorem P2M_GlobalTheory_FundDel_actVB_tmul__a0518fb1b5c1 (g : G) (v : V) (b : B) :
    actVB PD ρ g (v ⊗ₜ[Qp] b) = ρ g v ⊗ₜ[Qp] PD.actB g b := by sorry

alias «GlobalTheory».«FundDel».«actVB_tmul'» := P2M_GlobalTheory_FundDel_actVB_tmul__a0518fb1b5c1

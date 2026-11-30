-- Prove2me | Theorems.hex_64.hex_a9.Thm_P2M_GlobalTheory_TrivCrys_jK__injective_e3d9d1f343db
-- name    : P2M_GlobalTheory_TrivCrys_jK__injective_e3d9d1f343db
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:15:25.271627+00:00
-- url     : https://prove2.me/theorems/64a9f9da-809a-5d57-a39b-78a0a4ecf122
-- title:
--   P2 M Global Theory Triv Crys j K  injective e3d9d1f343db: P2 M Global Theory Triv Crys j K  injective e3d9d1f343db
-- statement:
--   The P2 M Global Theory Triv Crys j K  injective e3d9d1f343db construction uses the P2 M Global Theory Triv Crys j K  injective e3d9d1f343db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TrivCrysJumpZero.lean#L131-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TrivCrysJumpZero.lean#L131-L140

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_5d.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TrivCrysJumpZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.TrivCrys
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    {ρ : Representation LL G V}

theorem P2M_GlobalTheory_TrivCrys_jK__injective_e3d9d1f343db [Module.Finite Qp V] : Function.Injective (jK₀ PD (LL := LL) (V := V)) := by sorry

alias «GlobalTheory».«TrivCrys».«jK₀_injective» := P2M_GlobalTheory_TrivCrys_jK__injective_e3d9d1f343db

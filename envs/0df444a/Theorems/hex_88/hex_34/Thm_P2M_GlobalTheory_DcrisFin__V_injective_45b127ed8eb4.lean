-- Prove2me | Theorems.hex_88.hex_34.Thm_P2M_GlobalTheory_DcrisFin__V_injective_45b127ed8eb4
-- name    : P2M_GlobalTheory_DcrisFin__V_injective_45b127ed8eb4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:19.266996+00:00
-- url     : https://prove2.me/theorems/88347f9f-b29a-560b-a153-945c7b521082
-- title:
--   P2 M Global Theory Dcris Fin  V injective 45b127ed8eb4: P2 M Global Theory Dcris Fin  V injective 45b127ed8eb4
-- statement:
--   The P2 M Global Theory Dcris Fin  V injective 45b127ed8eb4 construction uses the P2 M Global Theory Dcris Fin  V injective 45b127ed8eb4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DcrisFiniteOfIsDR.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DcrisFiniteOfIsDR.lean#L24-L28

import Mathlib
import Definitions.hex_88.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CrystallineCocycles
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DcrisFiniteOfIsDR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DcrisFin
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]

theorem P2M_GlobalTheory_DcrisFin__V_injective_45b127ed8eb4 : Function.Injective (ιV PD (LL := LL) (V := V)) := by sorry

alias «GlobalTheory».«DcrisFin».«ιV_injective» := P2M_GlobalTheory_DcrisFin__V_injective_45b127ed8eb4

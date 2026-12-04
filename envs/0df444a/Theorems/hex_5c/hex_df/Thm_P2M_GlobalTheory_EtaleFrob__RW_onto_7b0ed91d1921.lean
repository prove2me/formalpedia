-- Prove2me | Theorems.hex_5c.hex_df.Thm_P2M_GlobalTheory_EtaleFrob__RW_onto_7b0ed91d1921
-- name    : P2M_GlobalTheory_EtaleFrob__RW_onto_7b0ed91d1921
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:17:25.867504+00:00
-- url     : https://prove2.me/theorems/5cdf4d14-a8c2-5b0a-bf1c-20e560d15b28
-- title:
--   P2 M Global Theory Etale Frob  RW onto 7b0ed91d1921: P2 M Global Theory Etale Frob  RW onto 7b0ed91d1921
-- statement:
--   The P2 M Global Theory Etale Frob  RW onto 7b0ed91d1921 construction uses the P2 M Global Theory Etale Frob  RW onto 7b0ed91d1921 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachEtaleModuleFrobeniusBasis.lean#L139-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachEtaleModuleFrobeniusBasis.lean#L139-L144

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_f0.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ApplyLayers
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_89.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachEtaleModuleFrobeniusBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EtaleFrob
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module

theorem P2M_GlobalTheory_EtaleFrob__RW_onto_7b0ed91d1921 {l : ℕ} [Fact l.Prime] (LL : FinExt l) : Function.Surjective (φRW LL) := by sorry

alias «GlobalTheory».«EtaleFrob».«φRW_onto» := P2M_GlobalTheory_EtaleFrob__RW_onto_7b0ed91d1921

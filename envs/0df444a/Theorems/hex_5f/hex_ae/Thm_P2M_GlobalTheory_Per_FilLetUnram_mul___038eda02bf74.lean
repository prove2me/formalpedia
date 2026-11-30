-- Prove2me | Theorems.hex_5f.hex_ae.Thm_P2M_GlobalTheory_Per_FilLetUnram_mul___038eda02bf74
-- name    : P2M_GlobalTheory_Per_FilLetUnram_mul___038eda02bf74
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:41:25.043423+00:00
-- url     : https://prove2.me/theorems/5faea659-8cc6-593d-a925-0de483c47ea5
-- title:
--   P2 M Global Theory Per Fil Let Unram mul   038eda02bf74: P2 M Global Theory Per Fil Let Unram mul   038eda02bf74
-- statement:
--   The P2 M Global Theory Per Fil Let Unram mul   038eda02bf74 construction uses the P2 M Global Theory Per Fil Let Unram mul   038eda02bf74 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ISupIndepDdRE.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ISupIndepDdRE.lean#L31-L38

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GradedSeries
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLines
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.FilLetUnram
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)

theorem P2M_GlobalTheory_Per_FilLetUnram_mul___038eda02bf74 (c : K₀) (d : V ⊗[Qp] B) :
    mulVdR (K := K) (BdR := BdR) (V := V) (LL := LL) (algebraMap K₀ K c)
        (ιV PD (LL := LL) (V := V) d) =
      ιV PD (LL := LL) (V := V) (mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) c d) := by sorry

alias «GlobalTheory».«Per».«FilLetUnram».«mul_ι» := P2M_GlobalTheory_Per_FilLetUnram_mul___038eda02bf74

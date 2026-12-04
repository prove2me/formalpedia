-- Prove2me | Theorems.hex_59.hex_b3.Thm_GlobalTheory_NL_CompD_indep_of_span
-- name    : GlobalTheory.NL.CompD.indep_of_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:34:26.127772+00:00
-- url     : https://prove2.me/theorems/59b36873-845f-5c29-87ab-14b18add2678
-- title:
--   Comp D: indep of span
-- statement:
--   The Comp D construction uses the indep of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamComponentWachLetterBasisFiltration.lean#L59-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamComponentWachLetterBasisFiltration.lean#L59-L81

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_76.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamDieudonneSpansTensorDeRhamPeriods
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CompD

theorem GlobalTheory.NL.CompD.indep_of_span {L R D : Type} [Field L] [CommRing R] (ι : L → R) [AddCommGroup D] [Module L D]
    [FiniteDimensional L D] {n : ℕ} (hn : finrank L D = n) (A : D →+ (Fin n → R))
    (hA : ∀ c x, A (c • x) = ι c • A x) (hspan : Submodule.span R (Set.range A) = ⊤)
    {r : ℕ} (d : Fin r → D) (hd : LinearIndependent L d) : LinearIndependent R fun a => A (d a) := by sorry

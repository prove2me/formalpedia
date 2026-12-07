-- Prove2me | Theorems.hex_86.hex_5e.Thm_GlobalTheory_T_weierstrass_preparation_wittOfTiltFiniteField
-- name    : GlobalTheory.T.weierstrass_preparation_wittOfTiltFiniteField
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:21:55.333963+00:00
-- url     : https://prove2.me/theorems/865eddb9-a8bd-5c0b-b8e7-cd9e2127ec79
-- title:
--   T: weierstrass preparation witt Of Tilt Finite Field
-- statement:
--   The T construction uses the weierstrass preparation witt Of Tilt Finite Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeierstrassPreparationWittOfTiltFiniteFieldStatement.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeierstrassPreparationWittOfTiltFiniteFieldStatement.lean#L13-L16

import Mathlib
import Definitions.hex_a6.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeierstrassPreparationWittOfTiltFiniteField
import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_0a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisPrescribedUnramifiedKummer
import Definitions.hex_4f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdSubOfDvdSubX
import Definitions.hex_0d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeierstrassPreparationWittOfTiltFiniteFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weierstrass_preparation_wittOfTiltFiniteField : ∀ (l : ℕ) [Fact l.Prime] (a : ℕ) [NeZero a] (g : (Wq l a)⟦X⟧), ¬ (l : (Wq l a)⟦X⟧) ∣ g →
    ∃ (P : Polynomial (Wq l a)) (U : (Wq l a)⟦X⟧), IsUnit U ∧ P.Monic ∧
      (∀ i < P.natDegree, (l : Wq l a) ∣ P.coeff i) ∧ g = U * (P : (Wq l a)⟦X⟧) := by sorry

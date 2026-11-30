-- Prove2me | Theorems.hex_bc.hex_3b.Thm_GlobalTheory_RedCharpoly_charpoly_eq_cpOn
-- name    : GlobalTheory.RedCharpoly.charpoly_eq_cpOn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:33:40.501865+00:00
-- url     : https://prove2.me/theorems/bc3b3df0-d6b0-5daa-8983-da7cb4ca950e
-- title:
--   Red Charpoly: charpoly eq cp On
-- statement:
--   The Red Charpoly construction uses the charpoly eq cp On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SameSSModRepLatRepIff.lean#L200-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SameSSModRepLatRepIff.lean#L200-L209

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfFiniteDimensional
import Definitions.hex_80.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittSemisimpleMatrixRepresentationsStatement
import Definitions.hex_be.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameSSModRepLatRepIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RedCharpoly
variable {k G : Type} [Field k] [Group G]

theorem GlobalTheory.RedCharpoly.charpoly_eq_cpOn {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) (g : G) :
    haveI : FiniteDimensional k ρ.asModule := inferInstanceAs (FiniteDimensional k V)
    LinearMap.charpoly (ρ g) = GlobalTheory.ConsCompare.cpOn k (MonoidAlgebra.of k G g) ρ.asModule := by sorry

-- Prove2me | Theorems.hex_b8.hex_0c.Thm_GlobalTheory_WeightRealExt_polyMat_congr
-- name    : GlobalTheory.WeightRealExt.polyMat_congr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:47:56.100912+00:00
-- url     : https://prove2.me/theorems/b80c4ecb-b407-5e73-af5c-2e3aac795605
-- title:
--   Weight Real Ext: poly Mat congr
-- statement:
--   The Weight Real Ext construction uses the poly Mat congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAdelicExtensionOfAlgebraicWeightDefiniteUn.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAdelicExtensionOfAlgebraicWeightDefiniteUn.lean#L62-L65

import Mathlib
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProdRecSatakeLL
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_c3.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DefiniteUnitaryAutFormEqZeroOfFinitePoints
import Definitions.hex_41.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdelicExtensionOfAlgebraicWeightDefiniteUn
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open Matrix Pointwise
open GlobalTheory GlobalTheory.WeightRealExt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.WeightRealExt.polyMat_congr {ι : Type} (P : ι → ι → MvPolynomial ((E →+* ℂ) × Fin n × Fin n) ℂ) {g h : UA E n}
    (e : cInf g = cInf h) : polyMat P g = polyMat P h := by sorry

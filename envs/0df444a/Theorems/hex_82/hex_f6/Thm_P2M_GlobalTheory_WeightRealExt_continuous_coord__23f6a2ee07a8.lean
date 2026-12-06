-- Prove2me | Theorems.hex_82.hex_f6.Thm_P2M_GlobalTheory_WeightRealExt_continuous_coord__23f6a2ee07a8
-- name    : P2M_GlobalTheory_WeightRealExt_continuous_coord__23f6a2ee07a8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:13:40.667582+00:00
-- url     : https://prove2.me/theorems/82f64749-13d5-5602-a61d-6be9390b671d
-- title:
--   P2 M Global Theory Weight Real Ext continuous coord  23f6a2ee07a8: P2 M Global Theory Weight Real Ext continuous coord  23f6a2ee07a8
-- statement:
--   The P2 M Global Theory Weight Real Ext continuous coord  23f6a2ee07a8 construction uses the P2 M Global Theory Weight Real Ext continuous coord  23f6a2ee07a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAdelicExtensionOfAlgebraicWeightDefiniteUn.lean#L83-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAdelicExtensionOfAlgebraicWeightDefiniteUn.lean#L83-L87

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
omit [NumberField E] [IsCMField E]

theorem P2M_GlobalTheory_WeightRealExt_continuous_coord__23f6a2ee07a8 (τ : E →+* ℂ) : Continuous (coord τ) := by sorry

alias «GlobalTheory».«WeightRealExt».«continuous_coord'» := P2M_GlobalTheory_WeightRealExt_continuous_coord__23f6a2ee07a8

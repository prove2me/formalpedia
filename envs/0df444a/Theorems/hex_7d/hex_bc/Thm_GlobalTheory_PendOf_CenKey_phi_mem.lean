-- Prove2me | Theorems.hex_7d.hex_bc.Thm_GlobalTheory_PendOf_CenKey_phi_mem
-- name    : GlobalTheory.PendOf.CenKey.phi_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:29:06.515605+00:00
-- url     : https://prove2.me/theorems/7dbc02cf-1339-5016-99f0-8b14cb49ad86
-- title:
--   Cen Key: phi mem
-- statement:
--   The Cen Key construction uses the phi mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComparisonMapIntertwinesGroupAlgebraAction.lean#L19-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComparisonMapIntertwinesGroupAlgebraAction.lean#L19-L33

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_52.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComparisonMapIntertwinesGroupAlgebraAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf Formalism.MainNotions.PairedCharacterCondition
open scoped TensorProduct
open GlobalTheory GlobalTheory.PendOf GlobalTheory.PendOf.CenKey

theorem GlobalTheory.PendOf.CenKey.phi_mem (D : D7) (i : D.nd.Loc) (S : Sec D i)
    (u : TensorProduct (D.nd.O i) (KK D.nd i) (D.nd.Mt i)) :
    S.Φ u ∈ ⨆ P ∈ {P | D.naut.ptV i P ≠ none}, D.naut.typeV i P := by sorry

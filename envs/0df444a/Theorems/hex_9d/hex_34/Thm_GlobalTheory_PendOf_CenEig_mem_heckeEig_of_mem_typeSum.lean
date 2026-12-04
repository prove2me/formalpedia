-- Prove2me | Theorems.hex_9d.hex_34.Thm_GlobalTheory_PendOf_CenEig_mem_heckeEig_of_mem_typeSum
-- name    : GlobalTheory.PendOf.CenEig.mem_heckeEig_of_mem_typeSum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:29:27.817919+00:00
-- url     : https://prove2.me/theorems/9d3474b9-7069-5870-bf65-936c30c12454
-- title:
--   Cen Eig: mem hecke Eig of mem type Sum
-- statement:
--   The Cen Eig construction uses the mem hecke Eig of mem type Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemHeckeEigOfImageMovedByCentre.lean#L20-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemHeckeEigOfImageMovedByCentre.lean#L20-L50

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_4a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeSpaceProjectionEigenOfLocalisedFormsSection
import Definitions.hex_e8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemHeckeEigOfImageMovedByCentre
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
noncomputable section
open GlobalTheory GlobalTheory.PendOf GlobalTheory.PendOf.CenEig

theorem GlobalTheory.PendOf.CenEig.mem_heckeEig_of_mem_typeSum (D : D7) (i : D.nd.Loc) (S : Sec D i) (x : D.nd.X i)
    (w : TensorProduct (D.nd.O i) (KK D.nd i) (D.nd.Mt i)) (hw : S.Φ w ∈ typeSum D i (some x)) :
    w ∈ heckeEig (D.nd.T i) (D.nd.act i) x := by sorry

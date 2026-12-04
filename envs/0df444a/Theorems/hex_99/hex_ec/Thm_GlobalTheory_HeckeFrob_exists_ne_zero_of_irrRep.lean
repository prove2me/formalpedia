-- Prove2me | Theorems.hex_99.hex_ec.Thm_GlobalTheory_HeckeFrob_exists_ne_zero_of_irrRep
-- name    : GlobalTheory.HeckeFrob.exists_ne_zero_of_irrRep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:15:22.054748+00:00
-- url     : https://prove2.me/theorems/99ec5176-eb28-5491-9694-10167bbd7546
-- title:
--   Hecke Frob: exists ne zero of irr Rep
-- statement:
--   The Hecke Frob construction uses the exists ne zero of irr Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AutRepIsotypicSplitPlaceLocalComponent.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AutRepIsotypicSplitPlaceLocalComponent.lean#L14-L21

import Mathlib
import Definitions.hex_82.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjSplit
import Definitions.hex_d1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecomposition
import Definitions.hex_fe.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AutRepIsotypicSplitPlaceLocalComponent
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.HeckeFrob

theorem GlobalTheory.HeckeFrob.exists_ne_zero_of_irrRep {G : Type} [Group G] [TopologicalSpace G] (σ : GlobalTheory.SmGL.IrrRep G) :
    ∃ a : σ.V, a ≠ 0 := by sorry

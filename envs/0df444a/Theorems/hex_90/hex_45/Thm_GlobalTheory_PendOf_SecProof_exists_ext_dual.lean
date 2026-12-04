-- Prove2me | Theorems.hex_90.hex_45.Thm_GlobalTheory_PendOf_SecProof_exists_ext_dual
-- name    : GlobalTheory.PendOf.SecProof.exists_ext_dual
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:42:30.439409+00:00
-- url     : https://prove2.me/theorems/9045cd5c-422d-5c7b-b714-06a30680be2d
-- title:
--   Sec Proof: exists ext dual
-- statement:
--   The Sec Proof construction uses the exists ext dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyLocalisedFormsTypeSectionHecke.lean#L30-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyLocalisedFormsTypeSectionHecke.lean#L30-L44

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_74.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeSpaceProjectionToPointEigenspaces
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_9c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyLocalisedFormsTypeSectionHecke
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
noncomputable section
open GlobalTheory GlobalTheory.PendOf GlobalTheory.PendOf.SecProof
open GlobalTheory.EtaJoin.TypeTieProof Formalism.L2.NG Formalism.AUTREP ReciprocityTheory.Aut

theorem GlobalTheory.PendOf.SecProof.exists_ext_dual {D : D7} (i : D.nd.Loc)
    (φ : Module.Dual (FractionRing (D.nd.O i)) (TensorProduct (D.nd.O i) (FractionRing (D.nd.O i)) (D.nd.Mt i))) :
    ∃ Ψ : D.what₂.Mt (D.nd.mu i) (D.nd.j i) →ₗ[ℂ] ℂ,
      ∀ y, Ψ (D.what₂.jMt _ _ y) = ioC i (φ (D.nd.prMt i y)) := by sorry

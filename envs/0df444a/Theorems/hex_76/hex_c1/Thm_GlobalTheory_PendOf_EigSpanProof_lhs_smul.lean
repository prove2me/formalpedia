-- Prove2me | Theorems.hex_76.hex_c1.Thm_GlobalTheory_PendOf_EigSpanProof_lhs_smul
-- name    : GlobalTheory.PendOf.EigSpanProof.lhs_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:28:13.05711+00:00
-- url     : https://prove2.me/theorems/76c14c6e-284d-5643-b798-f22883a5729b
-- title:
--   Eig Span Proof: lhs smul
-- statement:
--   The Eig Span Proof construction uses the lhs smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralActsOnHeckeEigenspaceOfTypeSections.lean#L167-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralActsOnHeckeEigenspaceOfTypeSections.lean#L167-L171

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_4a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeSpaceProjectionEigenOfLocalisedFormsSection
import Definitions.hex_f8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralActsOnHeckeEigenspaceOfTypeSections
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
open GlobalTheory GlobalTheory.PendOf GlobalTheory.PendOf.EigSpanProof
variable {D : D7}

theorem GlobalTheory.PendOf.EigSpanProof.lhs_smul {i : D.nd.Loc} (s : Sec D i) (r : D.nd.O i) (f : Module.End (D.nd.O i) (D.nd.Mt i))
    (w : TensorProduct (D.nd.O i) (KK D.nd i) (D.nd.Mt i)) :
    s.Φ ((r • f).baseChange (KK D.nd i) w) = iotaO D.nd D.naut i r • s.Φ (f.baseChange (KK D.nd i) w) := by sorry

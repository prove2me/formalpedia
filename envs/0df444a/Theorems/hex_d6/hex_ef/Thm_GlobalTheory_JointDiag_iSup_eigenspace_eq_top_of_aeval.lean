-- Prove2me | Theorems.hex_d6.hex_ef.Thm_GlobalTheory_JointDiag_iSup_eigenspace_eq_top_of_aeval
-- name    : GlobalTheory.JointDiag.iSup_eigenspace_eq_top_of_aeval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:12:59.420939+00:00
-- url     : https://prove2.me/theorems/d6ef3be7-185e-5933-afb8-9d8ce308a54c
-- title:
--   Joint Diag: i Sup eigenspace eq top of aeval
-- statement:
--   The Joint Diag construction uses the i Sup eigenspace eq top of aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ISupEigenspaceEqTopOfAeval.lean#L32-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ISupEigenspaceEqTopOfAeval.lean#L32-L49

import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_5a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupEigenspaceEqTopOfAeval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.LiftLeaf GlobalTheory.SupLaw
open scoped TensorProduct
open GlobalTheory GlobalTheory.JointDiag

theorem GlobalTheory.JointDiag.iSup_eigenspace_eq_top_of_aeval {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    (f : Module.End K M) (p : K[X]) (hs : p.Separable) (hp : p.Splits) (h0 : aeval f p = 0) :
    ⨆ μ, f.eigenspace μ = ⊤ := by sorry

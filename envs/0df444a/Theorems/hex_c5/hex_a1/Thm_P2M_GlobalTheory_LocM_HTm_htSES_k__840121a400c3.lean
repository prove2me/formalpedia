-- Prove2me | Theorems.hex_c5.hex_a1.Thm_P2M_GlobalTheory_LocM_HTm_htSES_k__840121a400c3
-- name    : P2M_GlobalTheory_LocM_HTm_htSES_k__840121a400c3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:48:35.96824+00:00
-- url     : https://prove2.me/theorems/c5a116f4-5852-52d6-aa0a-c79f2b6e7f9f
-- title:
--   P2 M Global Theory Loc M HTm ht SES k  840121a400c3: P2 M Global Theory Loc M HTm ht SES k  840121a400c3
-- statement:
--   The P2 M Global Theory Loc M HTm ht SES k  840121a400c3 construction uses the P2 M Global Theory Loc M HTm ht SES k  840121a400c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/LatAtOmPHtEval.lean#L354-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/LatAtOmPHtEval.lean#L354-L357

import Mathlib
import Definitions.hex_cf.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsQuasicoherentDualOm
import Definitions.hex_1c.hex_15.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtOmPHtEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace NumberField
open scoped TensorProduct NNReal CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.Twist (resM)
open GlobalTheory.QCoh (IsFiniteQC pullbackSections)
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.HTSheaf GlobalTheory.HTLat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM
open HTm
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ}
open GlobalTheory.LocM.HTm
variable (ct : At S κ p)

theorem P2M_GlobalTheory_LocM_HTm_htSES_k__840121a400c3 {Z : ct.Mdl} {n : ℕ} (H : IsHTBlowup ct Z (ct.Xn n)) (τ : PsiT D) :
    At.SES.k₀ ((htmTrue ct).htSES Z τ) = n - 2 := by sorry

alias «GlobalTheory».«LocM».«HTm».«htSES_k₀» := P2M_GlobalTheory_LocM_HTm_htSES_k__840121a400c3

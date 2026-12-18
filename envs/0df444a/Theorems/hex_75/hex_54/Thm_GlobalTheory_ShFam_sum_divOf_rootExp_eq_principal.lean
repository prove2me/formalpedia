-- Prove2me | Theorems.hex_75.hex_54.Thm_GlobalTheory_ShFam_sum_divOf_rootExp_eq_principal
-- name    : GlobalTheory.ShFam.sum_divOf_rootExp_eq_principal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:26:12.4288+00:00
-- url     : https://prove2.me/theorems/755400fd-51a0-5a86-9c0d-80476dd69149
-- title:
--   Sh Fam: sum div Of root Exp eq principal
-- statement:
--   The Sh Fam construction uses the sum div Of root Exp eq principal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RootDivisorSumTrivial.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RootDivisorSumTrivial.lean#L45-L52

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_e4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatSectionIsFlatStatement
import Definitions.hex_1e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootDivisorSumTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (Φ : s.Flag)

theorem GlobalTheory.ShFam.sum_divOf_rootExp_eq_principal (k : s.Comp) (τ : D.what₂.Tau) :
    ∃ g, ∑ i : Fin N, divOf (Φ.C k) (rootExp S (τ, i)) = CartierDiv.principal g := by sorry

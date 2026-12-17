-- Prove2me | Theorems.hex_83.hex_89.Thm_GlobalTheory_RootSum_rootExp_eq
-- name    : GlobalTheory.RootSum.rootExp_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:46:50.759589+00:00
-- url     : https://prove2.me/theorems/83898afa-3718-5e5f-9ac4-ff883dd8401e
-- title:
--   Root Sum: root Exp eq
-- statement:
--   The Root Sum construction uses the root Exp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagRootDivisorRelation.lean#L64-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagRootDivisorRelation.lean#L64-L75

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_82.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmulMemBase
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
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
noncomputable section
open GlobalTheory GlobalTheory.RootSum
variable {D : D7} {A : Amb D} {N j : ℕ} (S : Sig A N j)
open Classical

theorem GlobalTheory.RootSum.rootExp_eq (x : DV.Rt D.what₂.Tau N) (l : Letter S.Dw) :
    rootExp S x l = if l = rootLetter S x then (if (x.2 : ℕ) < S.Dw.p then 1 else -1) else 0 := by sorry

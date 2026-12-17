-- Prove2me | Theorems.hex_6b.hex_56.Thm_GlobalTheory_RootSum_divOf_root
-- name    : GlobalTheory.RootSum.divOf_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:39:25.108506+00:00
-- url     : https://prove2.me/theorems/6b565843-b2a1-55e8-8941-56557e83b34c
-- title:
--   Root Sum: div Of root
-- statement:
--   The Root Sum construction uses the div Of root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagRootDivisorRelation.lean#L123-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagRootDivisorRelation.lean#L123-L130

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

theorem GlobalTheory.RootSum.divOf_root {κ : Lv A} {s : FinalTheorems S κ} (Φ : s.Flag) (k : s.Comp) (x : DV.Rt D.what₂.Tau N) :
    divOf (Φ.C k) (rootExp S x) =
      (if (x.2 : ℕ) < S.Dw.p then 1 else -1 : ℤ) • (Φ.C k).gr (rootLetter S x).1 (rootLetter S x).2 := by sorry

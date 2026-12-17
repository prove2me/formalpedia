-- Prove2me | Theorems.hex_54.hex_17.Thm_GlobalTheory_RootSum_rootLetter_key
-- name    : GlobalTheory.RootSum.rootLetter_key
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:46:46.676477+00:00
-- url     : https://prove2.me/theorems/54175ae1-dae7-5d6e-bce9-08a0f8c71de4
-- title:
--   Root Sum: root Letter key
-- statement:
--   The Root Sum construction uses the root Letter key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagRootDivisorRelation.lean#L77-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagRootDivisorRelation.lean#L77-L83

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

theorem GlobalTheory.RootSum.rootLetter_key (x : DV.Rt D.what₂.Tau N) :
    ((rootLetter S x).1, ((rootLetter S x).2 : ℕ)) =
      if (x.2 : ℕ) < S.Dw.p then (DV.tauEmb D x.1, (x.2 : ℕ))
      else (conjEmb (DV.tauEmb D x.1), S.Dw.p + S.Dw.q - 1 - x.2) := by sorry

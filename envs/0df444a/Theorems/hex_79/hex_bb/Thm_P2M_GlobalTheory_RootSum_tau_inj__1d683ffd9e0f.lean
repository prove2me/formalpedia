-- Prove2me | Theorems.hex_79.hex_bb.Thm_P2M_GlobalTheory_RootSum_tau_inj__1d683ffd9e0f
-- name    : P2M_GlobalTheory_RootSum_tau_inj__1d683ffd9e0f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:43:02.115488+00:00
-- url     : https://prove2.me/theorems/79bb6b32-ed9d-556b-b7ff-8f6efb845a51
-- title:
--   P2 M Global Theory Root Sum tau inj  1d683ffd9e0f: P2 M Global Theory Root Sum tau inj  1d683ffd9e0f
-- statement:
--   The P2 M Global Theory Root Sum tau inj  1d683ffd9e0f construction uses the P2 M Global Theory Root Sum tau inj  1d683ffd9e0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagRootDivisorRelation.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagRootDivisorRelation.lean#L33-L34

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

theorem P2M_GlobalTheory_RootSum_tau_inj__1d683ffd9e0f {t t' : D.what₂.Tau} (h : DV.tauEmb D t = DV.tauEmb D t') : t = t' := by sorry

alias «GlobalTheory».«RootSum».«tau_inj'» := P2M_GlobalTheory_RootSum_tau_inj__1d683ffd9e0f

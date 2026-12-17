-- Prove2me | Theorems.hex_da.hex_2f.Thm_GlobalTheory_RootSum_eq_tau_or_conj
-- name    : GlobalTheory.RootSum.eq_tau_or_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:51:11.49048+00:00
-- url     : https://prove2.me/theorems/da2f532a-7a6d-5afe-b3c7-0274a19dc318
-- title:
--   Root Sum: eq tau or conj
-- statement:
--   The Root Sum construction uses the eq tau or conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagRootDivisorRelation.lean#L39-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagRootDivisorRelation.lean#L39-L55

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

theorem GlobalTheory.RootSum.eq_tau_or_conj (σ : D.host.E →+* ℂ) :
    (σ (A.H.rt : D.host.E) = A.H.rt0 ∧ ∃ t, σ = DV.tauEmb D t) ∨
      (σ (A.H.rt : D.host.E) ≠ A.H.rt0 ∧ ∃ t, σ = conjEmb (DV.tauEmb D t)) := by sorry

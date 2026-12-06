-- Prove2me | Theorems.hex_58.hex_3b.Thm_GlobalTheory_TrEll_GamAlg_toMatrix_lmul
-- name    : GlobalTheory.TrEll.GamAlg.toMatrix_lmul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:44:58.306222+00:00
-- url     : https://prove2.me/theorems/583b5f9e-a2ee-5964-b9ac-0cba34db2214
-- title:
--   Gam Alg: to Matrix lmul
-- statement:
--   The Gam Alg construction uses the to Matrix lmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TorusElementCharpolyRegularCentralizer.lean#L108-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TorusElementCharpolyRegularCentralizer.lean#L108-L115

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_32.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TorusElementCharpolyRegularCentralizer
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.GamAlg
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ} (P : PPol σ r)
  (k : Type) [CommRing k] [Algebra F k]

theorem GlobalTheory.TrEll.GamAlg.toMatrix_lmul {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι E (Fld P)) (y : Fld P) :
    LinearMap.toMatrix (bb P k b) (bb P k b) (Algebra.lmul (k ⊗[F] E) (k ⊗[F] Fld P) ((1 : k) ⊗ₜ[F] y)) =
      (Algebra.leftMulMatrix b y).map (inclR k) := by sorry

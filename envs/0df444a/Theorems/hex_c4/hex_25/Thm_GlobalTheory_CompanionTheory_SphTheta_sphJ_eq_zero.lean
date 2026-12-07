-- Prove2me | Theorems.hex_c4.hex_25.Thm_GlobalTheory_CompanionTheory_SphTheta_sphJ_eq_zero
-- name    : GlobalTheory.CompanionTheory.SphTheta.sphJ_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:23:26.808953+00:00
-- url     : https://prove2.me/theorems/c425e869-7a3c-5362-9ec3-a4c2a1ea7234
-- title:
--   Sph Theta: sph J eq zero
-- statement:
--   The Sph Theta construction uses the sph J eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalSplitOfPointwise.lean#L83-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalSplitOfPointwise.lean#L83-L106

import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_63.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalSplitOfPointwise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.SphTheta.sphJ_eq_zero (c₁ c₂ : Fˣ →* ℂˣ) {D m : F} (hm : m ≠ 0)
    (h : ¬ modulus D ≤ modulus m ^ 2) (u : Fˣ) : sphJ c₁ c₂ D m u = 0 := by sorry

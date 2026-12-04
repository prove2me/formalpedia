-- Prove2me | Theorems.hex_cc.hex_1d.Thm_GroundTheory_Global_DirichletHecke_coe_heckeCharacter_finiteEmbedding_inv_val
-- name    : GroundTheory.Global.DirichletHecke.coe_heckeCharacter_finiteEmbedding_inv_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:43.50111+00:00
-- url     : https://prove2.me/theorems/cc1d49d8-3bfb-5ebb-93e0-c2fdcfc353aa
-- title:
--   Dirichlet Hecke: coe hecke Character finite Embedding inv val
-- statement:
--   The Dirichlet Hecke construction uses the coe hecke Character finite Embedding inv val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticDirichletConductor.lean#L130-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticDirichletConductor.lean#L130-L167

import Mathlib
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

theorem GroundTheory.Global.DirichletHecke.coe_heckeCharacter_finiteEmbedding_inv_val {v : HeightOneSpectrum (𝓞 ℚ)} (hv : prime v ∣ N)
    (b : (ZMod N)ˣ) (hb : ZMod.unitsMap (Nat.ordCompl_dvd N (prime v)) b = 1)
    {a : (v.adicCompletion ℚ)ˣ}
    (ha : padicRingEquiv v (a : v.adicCompletion ℚ) = (((b : ZMod N).val : ℕ) : ℚ_[prime v])⁻¹) :
    ‖padicRingEquiv v (a : v.adicCompletion ℚ)‖ = 1 ∧
      (heckeCharacter χ (IdeleClassGroup.mk ℚ (finiteEmbedding v a)) : ℂ) = χ b := by sorry

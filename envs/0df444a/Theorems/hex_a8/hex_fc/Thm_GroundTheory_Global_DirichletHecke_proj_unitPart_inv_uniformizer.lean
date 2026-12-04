-- Prove2me | Theorems.hex_a8.hex_fc.Thm_GroundTheory_Global_DirichletHecke_proj_unitPart_inv_uniformizer
-- name    : GroundTheory.Global.DirichletHecke.proj_unitPart_inv_uniformizer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:44:32.508704+00:00
-- url     : https://prove2.me/theorems/a8fc8c37-5f46-585d-8a7a-b5a6b93b8bb4
-- title:
--   Dirichlet Hecke: proj unit Part inv uniformizer
-- statement:
--   The Dirichlet Hecke construction uses the proj unit Part inv uniformizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeLocal.lean#L166-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeLocal.lean#L166-L195

import Mathlib
import Definitions.hex_b5.hex_6f.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeDefs
import Definitions.hex_28.hex_8e.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal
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
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

theorem GroundTheory.Global.DirichletHecke.proj_unitPart_inv_uniformizer {N : ℕ} [NeZero N] {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : ¬ prime v ∣ N) :
    ProfiniteInteger.proj (modulus N)
      (((unitPart (IdeleClassGroup.mk ℚ (finiteEmbedding v (uniformizer v))))⁻¹ : ℤ̂ˣ) : ℤ̂) =
      (prime v : ZMod N) := by sorry

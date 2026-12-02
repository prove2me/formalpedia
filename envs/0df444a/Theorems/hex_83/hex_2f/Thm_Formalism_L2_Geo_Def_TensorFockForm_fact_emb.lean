-- Prove2me | Theorems.hex_83.hex_2f.Thm_Formalism_L2_Geo_Def_TensorFockForm_fact_emb
-- name    : Formalism.L2.Geo.Def.TensorFockForm.fact_emb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:18:56.617048+00:00
-- url     : https://prove2.me/theorems/832f239e-f56d-5249-bac7-9cc88a2cf040
-- title:
--   Tensor Fock Form: fact emb
-- statement:
--   The Tensor Fock Form construction uses the fact emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/TensorFockHolds.lean#L53-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/TensorFockHolds.lean#L53-L68

import Definitions.hex_46.hex_9d.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_KroneckerProductDet
import Definitions.hex_0b.hex_30.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ProdFactorialSupportSubSingle
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial
open scoped Kronecker
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.Def
open Formalism.L2.Geo.Def.TensorFockForm
open Formalism.REAL
variable {T σ : Type} [Fintype T] [DecidableEq T]

theorem Formalism.L2.Geo.Def.TensorFockForm.fact_emb (g : T → σ →₀ ℕ) :
    ∏ x ∈ (emb g).support, (emb g x).factorial = ∏ τ, ∏ k ∈ (g τ).support, (g τ k).factorial := by sorry

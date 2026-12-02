-- Prove2me | Theorems.hex_88.hex_90.Thm_Formalism_L2_Geo_Def_TensorFockForm_fact_subset
-- name    : Formalism.L2.Geo.Def.TensorFockForm.fact_subset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T14:10:22.455992+00:00
-- url     : https://prove2.me/theorems/8890fe25-dfdc-53e0-89d1-37ad923c4dad
-- title:
--   Tensor Fock Form: fact subset
-- statement:
--   The Tensor Fock Form construction uses the fact subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/TensorFockHolds.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/TensorFockHolds.lean#L49-L51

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

theorem Formalism.L2.Geo.Def.TensorFockForm.fact_subset {α : Type} (u : α →₀ ℕ) (S : Finset α) (h : u.support ⊆ S) :
    ∏ k ∈ u.support, (u k).factorial = ∏ k ∈ S, (u k).factorial := by sorry

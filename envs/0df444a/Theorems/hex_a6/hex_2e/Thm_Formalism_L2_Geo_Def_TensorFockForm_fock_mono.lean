-- Prove2me | Theorems.hex_a6.hex_2e.Thm_Formalism_L2_Geo_Def_TensorFockForm_fock_mono
-- name    : Formalism.L2.Geo.Def.TensorFockForm.fock_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:18:52.305923+00:00
-- url     : https://prove2.me/theorems/a62e9512-df8e-5169-95d9-66f58babb754
-- title:
--   Tensor Fock Form: fock mono
-- statement:
--   The Tensor Fock Form construction uses the fock mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/TensorFockHolds.lean#L85-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/TensorFockHolds.lean#L85-L91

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
open Classical

theorem Formalism.L2.Geo.Def.TensorFockForm.fock_mono (u v : σ →₀ ℕ) (a b : ℂ) :
    fockF (monomial u a) (monomial v b) =
      if u = v then a * star b * ((∏ k ∈ u.support, (u k).factorial : ℕ) : ℂ) else 0 := by sorry

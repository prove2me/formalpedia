-- Prove2me | Theorems.hex_d6.hex_6e.Thm_Formalism_L2_Geo_Def_TensorFockForm_emb_inj
-- name    : Formalism.L2.Geo.Def.TensorFockForm.emb_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T14:10:07.71925+00:00
-- url     : https://prove2.me/theorems/d66e8543-508c-5964-ad48-0efc294863c9
-- title:
--   Tensor Fock Form: emb inj
-- statement:
--   The Tensor Fock Form construction uses the emb inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/TensorFockHolds.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/TensorFockHolds.lean#L43-L47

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

theorem Formalism.L2.Geo.Def.TensorFockForm.emb_inj : Function.Injective (emb : (T → σ →₀ ℕ) → T × σ →₀ ℕ) := by sorry

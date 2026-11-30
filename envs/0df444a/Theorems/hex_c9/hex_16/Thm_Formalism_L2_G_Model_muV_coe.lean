-- Prove2me | Theorems.hex_c9.hex_16.Thm_Formalism_L2_G_Model_muV_coe
-- name    : Formalism.L2.G.Model.muV_coe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:42:05.935636+00:00
-- url     : https://prove2.me/theorems/c916dc2b-cf05-48a9-90ff-f38a03203590
-- title:
--   Model: mu V coe
-- statement:
--   The Model construction uses the mu V coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/LPBase.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/LPBase.lean#L24-L24

import Definitions.hex_3f.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_NablaLTwEqMap
import Definitions.hex_f5.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LPBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {R K R' K' : Type} [CommRing R] [Field K] [Algebra R K] [CommRing R'] [Field K'] [Algebra R' K']
  {φK : K →+* K'}
  {X X' : Type} [AddCommGroup X] [Module K X] [Module R X] [IsScalarTower R K X]
  [AddCommGroup X'] [Module K' X'] [Module R' X'] [IsScalarTower R' K' X']
  (μ : X →ₛₗ[φK] X') (Vs : Submodule K X) (Vs' : Submodule K' X') (hV : ∀ z ∈ Vs, μ z ∈ Vs')

theorem Formalism.L2.G.Model.muV_coe (x : Vs) : ((muV μ Vs Vs' hV x : Vs') : X') = μ x.1 := by sorry

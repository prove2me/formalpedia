-- Prove2me | Theorems.hex_6d.hex_89.Thm_Formalism_MainNotions_flipOneThree_Pf_tnDelta_left
-- name    : Formalism.MainNotions.flipOneThree.Pf.tnDelta_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:04:38.830107+00:00
-- url     : https://prove2.me/theorems/6d895709-f4aa-5a7f-bb90-3047feffbacb
-- title:
--   Pf: tn Delta left
-- statement:
--   The Pf construction uses the tn Delta left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/Tensor.lean#L245-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/Tensor.lean#L245-L253

import Definitions.hex_fc.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfIndex
import Definitions.hex_e3.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankTensor
import Definitions.hex_dc.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsTransportGL
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility MvPolynomial
open TensorProduct
variable {Kf : Type} [Field Kf] {n' m : ℕ} (TT : Finset (Fin n'))

theorem Formalism.MainNotions.flipOneThree.Pf.tnDelta_left (s : Fin n') (hs : s ∈ TT) (f : MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf) :
    tnDelta (Kf := Kf) (m := m) TT (blockEmb Kf s f) =
      (Algebra.TensorProduct.includeLeft : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf →ₐ[Kf] MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf ⊗[Kf] MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) (blockEmb Kf s f) := by sorry

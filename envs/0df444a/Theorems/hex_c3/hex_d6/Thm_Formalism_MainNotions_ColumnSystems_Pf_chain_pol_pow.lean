-- Prove2me | Theorems.hex_c3.hex_d6.Thm_Formalism_MainNotions_ColumnSystems_Pf_chain_pol_pow
-- name    : Formalism.MainNotions.ColumnSystems.Pf.chain_pol_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T00:24:45.913839+00:00
-- url     : https://prove2.me/theorems/c3d6cc3a-1382-52e2-ac67-2eecf33f89d1
-- title:
--   Pf: chain pol pow
-- statement:
--   The Pf construction uses the chain pol pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MonomialSumEqProdTensor.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MonomialSumEqProdTensor.lean#L42-L50

import Definitions.hex_61.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_PreSys
import Definitions.hex_54.hex_10.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_DivDerZero
import Definitions.hex_92.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialSumEqProdTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
attribute [instance] PreSys.finC PreSys.finM

theorem Formalism.MainNotions.ColumnSystems.Pf.chain_pol_pow (K : Type) [CommRing K] {ι : Type} {n : ℕ} {d : ι → ℕ} {P : MvPolynomial (ι × Fin n) K}
    (h : P ∈ Pol K n d) (u : ℕ) : P ^ u ∈ Pol K n (fun i => u * d i) := by sorry

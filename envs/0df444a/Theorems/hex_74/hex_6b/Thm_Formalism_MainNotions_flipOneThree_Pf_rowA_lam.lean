-- Prove2me | Theorems.hex_74.hex_6b.Thm_Formalism_MainNotions_flipOneThree_Pf_rowA_lam
-- name    : Formalism.MainNotions.flipOneThree.Pf.rowA_lam
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:31:41.217293+00:00
-- url     : https://prove2.me/theorems/746b243d-41d1-424f-b273-597cb20b881b
-- title:
--   Pf: row A lam
-- statement:
--   The Pf construction uses the row A lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/NuOfLoZero.lean#L352-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/NuOfLoZero.lean#L352-L362

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
import Definitions.hex_de.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsIffIntegral
import Definitions.hex_75.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_NuOfLoZero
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems

theorem Formalism.MainNotions.flipOneThree.Pf.rowA_lam (hC : LamCoeffP) (hR : SubRowP) (K : Type) [Field K] (r : ℕ)
    (L : MvPolynomial (Bool × (Fin r × Fin r)) K →ₗ[K] K) (a : Fin (r + 1 + 1))
    (v t : MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) K) (d d' : ℕ) (hv : RowA a v d) (ht : RowA a t d') :
    RowA a (lamOf K r L (blockEmb K true v * blockEmb K false t)) (d + d') := by sorry

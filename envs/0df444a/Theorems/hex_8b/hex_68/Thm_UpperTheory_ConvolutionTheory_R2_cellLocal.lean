-- Prove2me | Theorems.hex_8b.hex_68.Thm_UpperTheory_ConvolutionTheory_R2_cellLocal
-- name    : UpperTheory.ConvolutionTheory.R2.cellLocal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:04:39.730951+00:00
-- url     : https://prove2.me/theorems/8b681f28-4e81-525e-9b0f-964bf8a01e4b
-- title:
--   R2: cell Local
-- statement:
--   The R2 construction uses the cell Local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/CellLocal.lean#L8-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/CellLocal.lean#L8-L47

import Definitions.hex_2d.hex_35.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_FiniteProjectionSingleSame
import Definitions.hex_03.hex_ff.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_CellLocal
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open scoped Classical
open UpperTheory.ConvolutionTheory.R2

theorem UpperTheory.ConvolutionTheory.R2.cellLocal :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] (ι : Type) (s : Finset ι) (c d : ι → R),
      (∀ j : ℕ, 0 < j → j ≤ s.card → IsUnit (j : R)) → (∀ i ∈ s, IsUnit (c i) ∨ IsUnit (d i)) →
        ∃ x : ℕ, ∀ i ∈ s, IsUnit (c i + d i * x) := by sorry

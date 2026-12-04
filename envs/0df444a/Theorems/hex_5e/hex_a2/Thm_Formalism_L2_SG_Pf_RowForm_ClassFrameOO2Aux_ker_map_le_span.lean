-- Prove2me | Theorems.hex_5e.hex_a2.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_ker_map_le_span
-- name    : Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux.ker_map_le_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:53:37.531207+00:00
-- url     : https://prove2.me/theorems/5ea23598-b083-58bd-8df2-b396fd54e41f
-- title:
--   Class Frame OO2 Aux: ker map le span
-- statement:
--   The Class Frame OO2 Aux construction uses the ker map le span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/OrthogonalComplementRational.lean#L38-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/OrthogonalComplementRational.lean#L38-L81

import Mathlib
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_76.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_OrthogonalComplementRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
open Module
open scoped Matrix

theorem Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux.ker_map_le_span {K L : Type*} [Field K] [Field L] (φ : K →+* L) {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n K) (z : n → L) (hz : (A.map φ) *ᵥ z = 0) :
    z ∈ Submodule.span L ((fun x : n → K => φ ∘ x) '' {x | A *ᵥ x = 0}) := by sorry

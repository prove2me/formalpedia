-- Prove2me | Theorems.hex_60.hex_eb.Thm_GlobalTheory_CoverFrameArith_mulVec_add_nsmul
-- name    : GlobalTheory.CoverFrameArith.mulVec_add_nsmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:26:21.574544+00:00
-- url     : https://prove2.me/theorems/60eba851-44a1-5754-9026-80a5dd9bf2e8
-- title:
--   Cover Frame Arith: mul Vec add nsmul
-- statement:
--   The Cover Frame Arith construction uses the mul Vec add nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrameBaseEqCoverFrameMovedByArithmetic.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrameBaseEqCoverFrameMovedByArithmetic.lean#L33-L35

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_9c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingSecond
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_36.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseCoverFramesDifferByRationalIsometry
import Definitions.hex_5f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverComponentEqImpliesBaseComponentEq
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemGroupOfCongruent
import Definitions.hex_39.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameBaseEqCoverFrameMovedByArithmetic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.Member GlobalTheory.CompRat GlobalTheory.FinalJoin
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.CoverFrameArith
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.CoverFrameArith.mulVec_add_nsmul {A : Type} [CommRing A] {n : ℕ} (m : Matrix (Fin n) (Fin n) A) (N : ℕ) (y y' : Fin n → A) :
    m *ᵥ (y + N • y') = m *ᵥ y + N • (m *ᵥ y') := by sorry

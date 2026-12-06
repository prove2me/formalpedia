-- Prove2me | Theorems.hex_89.hex_2f.Thm_GlobalTheory_CompanionTheory_NullFr_piece_null
-- name    : GlobalTheory.CompanionTheory.NullFr.piece_null
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:05:33.178347+00:00
-- url     : https://prove2.me/theorems/892f91e8-bff5-5b7b-b0e5-dbd583f2448d
-- title:
--   Null Fr: piece null
-- statement:
--   The Null Fr construction uses the piece null property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NullSingOfIdemEx.lean#L95-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NullSingOfIdemEx.lean#L95-L260

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_f6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarScalingMultiplicative
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_63.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasureUnitImage
import Definitions.hex_7d.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasureComplementImageEqZero
import Definitions.hex_d7.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointEqTranslate
import Definitions.hex_a7.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PieceMeasureLtTop
import Definitions.hex_e9.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDependentColumn
import Definitions.hex_9d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GUEqOneAdd
import Definitions.hex_fd.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGlGD
import Definitions.hex_03.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompInfSingleInfSelf
import Definitions.hex_d6.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFrameLeftInvGram
import Definitions.hex_f0.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NullSingOfIdemEx
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter GlobalTheory.CompanionTheory.NullFr
open scoped NNReal ENNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NullFr
variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [T2Space A]
  [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] {a r t : ℕ}
  [MeasurableSpace (Fx A a r)] [MeasurableSpace (Fx A a t)] [BorelSpace (Fx A a r × Fx A a t)]

theorem GlobalTheory.CompanionTheory.NullFr.piece_null (md : Aˣ →* ℝ≥0) (hmd : IsHaarMod md) (e f : A) (he : e * e = e) (hfe : f * e = f) (hf : IsFieldIdem f)
    (hnd : NonDiscreteAt f) (P : Fx A a r → Fx A r a) (ν : Measure (Fx A a r × Fx A a t)) (hfin : IsFiniteMeasureOnCompacts ν)
    (invS : ∀ y : Fx A r t, e • y = y → ν.map (fun z : Fx A a r × Fx A a t => (z.1, z.2 + z.1 * y)) = ν)
    (cov : ∀ g : GL (Fin t) A, e • (g.1 - 1) = g.1 - 1 → ν.map (fun z : Fx A a r × Fx A a t => (z.1, z.2 * g.1)) =
      ((md (Matrix.GeneralLinearGroup.det g))⁻¹ ^ (r + t) : ℝ≥0) • ν) (i : Fin t) (C : Set A) (hC : IsCompact C)
    (hC0 : C ∈ 𝓝 (0 : A)) : ν (Piece e f P i C) = 0 := by sorry

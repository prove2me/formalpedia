-- Prove2me | Theorems.hex_93.hex_81.Thm_P2M_GlobalTheory_CompanionTheory_StdChart_arch_iff__b7b5ee6ade05
-- name    : P2M_GlobalTheory_CompanionTheory_StdChart_arch_iff__b7b5ee6ade05
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T12:57:14.05506+00:00
-- url     : https://prove2.me/theorems/938112d7-ac0d-5006-bd45-9b506ee1a779
-- title:
--   P2 M Global Theory Companion Theory Std Chart arch iff  b7b5ee6ade05: P2 M Global Theory Companion Theory Std Chart arch iff  b7b5ee6ade05
-- statement:
--   The P2 M Global Theory Companion Theory Std Chart arch iff  b7b5ee6ade05 construction uses the P2 M Global Theory Companion Theory Std Chart arch iff  b7b5ee6ade05 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemUpperHalf.lean#L80-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemUpperHalf.lean#L80-L115

import Mathlib
import Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_1c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRxSymm
import Definitions.hex_d9.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemUpperHalf
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal Matrix TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open PositivityTheory.RgEis ResidueKilled.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdChart
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_CompanionTheory_StdChart_arch_iff__b7b5ee6ade05 (hI : DictInf) {σ : E →ₐ[F] E} (hCM : IsCMExt F E σ) (χ : (AF F ⊗[F] E)ˣ →* Circle) {ι : Type} [Fintype ι]
    [DecidableEq ι] (m : GL ι (AF F ⊗[F] E)) :
    (∀ w, Formalism.UG.bc (compInf F E w) m ∈ Formalism.UG.UJ (sigR _ σ) 1) ↔
      ∀ w', m.1.map ((adCM σ χ).φ w') ∈ Matrix.unitaryGroup ι ℂ := by sorry

alias «GlobalTheory».«CompanionTheory».«StdChart».«arch_iff'» := P2M_GlobalTheory_CompanionTheory_StdChart_arch_iff__b7b5ee6ade05

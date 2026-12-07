-- Prove2me | Theorems.hex_74.hex_89.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_map_finPart_mul_755023630c26
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_map_finPart_mul_755023630c26
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:28:10.520742+00:00
-- url     : https://prove2.me/theorems/748909ca-683e-5841-8ddd-a9d80e3e1b2f
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore map fin Part mul 755023630c26: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore map fin Part mul 755023630c26
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore map fin Part mul 755023630c26 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore map fin Part mul 755023630c26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/UnitaryElementPrescribedBlocks.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/UnitaryElementPrescribedBlocks.lean#L74-L76

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_7c.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDecompositionUnipotentLevi
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_3f.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_RealPtExHolds
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_6f.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_UnitaryElementPrescribedBlocks
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_map_finPart_mul_755023630c26 {D : D7} {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) (AF D.host.F ⊗[D.host.F] D.host.E)) (B : Matrix (Fin b) (Fin c) (AF D.host.F ⊗[D.host.F] D.host.E)) :
    (A * B).map (finPart D) = A.map (finPart D) * B.map (finPart D) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«map_finPart_mul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_map_finPart_mul_755023630c26

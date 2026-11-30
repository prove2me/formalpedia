-- Prove2me | Theorems.hex_bd.hex_7f.Thm_P2M_GlobalTheory_FockCompare_continuous_pi__ec9aeee47d9b
-- name    : P2M_GlobalTheory_FockCompare_continuous_pi__ec9aeee47d9b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:30:22.449071+00:00
-- url     : https://prove2.me/theorems/bd7f4552-8e0a-54b2-8200-1f6e173aa9db
-- title:
--   P2 M Global Theory Fock Compare continuous pi  ec9aeee47d9b: P2 M Global Theory Fock Compare continuous pi  ec9aeee47d9b
-- statement:
--   The P2 M Global Theory Fock Compare continuous pi  ec9aeee47d9b construction uses the P2 M Global Theory Fock Compare continuous pi  ec9aeee47d9b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsTopologicalRingAE.lean#L170-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsTopologicalRingAE.lean#L170-L172

import Mathlib
import Definitions.hex_57.hex_16.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedKfin
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Definitions.hex_47.hex_64.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FockOrthogonalDecomposition
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff ComplexOrder
open GlobalTheory GlobalTheory.FockCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
variable {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D}

theorem P2M_GlobalTheory_FockCompare_continuous_pi__ec9aeee47d9b (hθ : IsInfFam θ) (V W : HSp D) : Continuous (piW θ V W) := by sorry

alias «GlobalTheory».«FockCompare».«continuous_pi'» := P2M_GlobalTheory_FockCompare_continuous_pi__ec9aeee47d9b

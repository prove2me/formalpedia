-- Prove2me | Theorems.hex_bd.hex_34.Thm_GlobalTheory_Doubling_infMat_isometry
-- name    : GlobalTheory.Doubling.infMat_isometry
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:10:10.360705+00:00
-- url     : https://prove2.me/theorems/bd347ec9-6046-54ea-8d50-892e6202691b
-- title:
--   Doubling: inf Mat isometry
-- statement:
--   The Doubling construction uses the inf Mat isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StabiliserEqCentraliserCartan.lean#L223-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StabiliserEqCentraliserCartan.lean#L223-L226

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisAdaptedToCartanInvolution
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct Matrix ComplexOrder
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.IndefR.Datum (IsCartanInv InfFam compAt)
open Formalism.MainNotions.StandardLattice (infMat)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {θ : InfFam D}
variable {V : HSp D} {a : GL (Fin V.rank) (AE D)}

theorem GlobalTheory.Doubling.infMat_isometry (hθ : IsInfFam θ) (τ : D.what₂.Tau) (g : GA D V) :
    (infMat D.sp.cm.sig V.gram (θ τ) g)ᴴ * gramAt D V τ * infMat D.sp.cm.sig V.gram (θ τ) g = gramAt D V τ := by sorry

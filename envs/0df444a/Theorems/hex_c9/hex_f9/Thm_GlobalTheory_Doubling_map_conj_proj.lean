-- Prove2me | Theorems.hex_c9.hex_f9.Thm_GlobalTheory_Doubling_map_conj_proj
-- name    : GlobalTheory.Doubling.map_conj_proj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:09:59.457243+00:00
-- url     : https://prove2.me/theorems/c9f9ed9b-9d42-568c-a201-9a313711db9f
-- title:
--   Doubling: map conj proj
-- statement:
--   The Doubling construction uses the map conj proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StabiliserEqCentraliserCartan.lean#L165-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StabiliserEqCentraliserCartan.lean#L165-L172

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisAdaptedToCartanInvolution
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {w : InfinitePlace F}
omit [NumberField E]

theorem GlobalTheory.Doubling.map_conj_proj (τ : EmbOver E w) (J : Matrix (Fin n) (Fin n) E) (a : GL (Fin n) (AF F ⊗[F] E)) (g : GAd σ J) :
    ((bc (compInf F E w) a)⁻¹ * AdelicU.matHom _ σ J (projArch σ J w g) * bc (compInf F E w) a).1.map (infEmb τ) =
      ((a⁻¹).1.map (compInf F E w)).map (infEmb τ) * infMat σ J (infProj τ) g *
        (a.1.map (compInf F E w)).map (infEmb τ) := by sorry

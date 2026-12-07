-- Prove2me | Theorems.hex_91.hex_3d.Thm_UpperTheory_V_Hi_Up_isoSub
-- name    : UpperTheory.V.Hi.Up.isoSub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:35:56.535666+00:00
-- url     : https://prove2.me/theorems/913d9433-ac41-5e00-856e-8af1d65e178f
-- title:
--   Up: iso Sub
-- statement:
--   The Up construction uses the iso Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/UpOperatorEigenvalues/MemOrdC.lean#L68-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/UpOperatorEigenvalues/MemOrdC.lean#L68-L93

import Definitions.hex_d2.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CoefficientRepTrivialOnUnramified
import Definitions.hex_91.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpNat
import Definitions.hex_f8.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpMul
import Definitions.hex_fc.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_UpOperatorEigenvalues_MemOrdC
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CuspRep UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.Up
variable {H M : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [AddCommGroup M] [Module ℂ M]
  {ρ : Representation ℂ H M} {Y : Submodule ℂ M} {σ : SmIrr H}

theorem UpperTheory.V.Hi.Up.isoSub (h : IsoSum ρ Y σ) (Z : Submodule ℂ M) (hZY : Z ≤ Y) (hne : Z ≠ ⊥) (hZ : ∀ g, ∀ z ∈ Z, ρ g z ∈ Z) :
    ∃ p : σ.V →ₗ[ℂ] M, (∀ g v, p (σ.ρ g v) = ρ g (p v)) ∧ LinearMap.range p ≤ Z ∧ Function.Injective p := by sorry

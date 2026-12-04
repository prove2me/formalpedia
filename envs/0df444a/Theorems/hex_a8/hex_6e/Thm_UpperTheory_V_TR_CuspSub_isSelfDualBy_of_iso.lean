-- Prove2me | Theorems.hex_a8.hex_6e.Thm_UpperTheory_V_TR_CuspSub_isSelfDualBy_of_iso
-- name    : UpperTheory.V.TR.CuspSub.isSelfDualBy_of_iso
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:14:13.534489+00:00
-- url     : https://prove2.me/theorems/a86ea5d3-c3b1-5124-9797-f47123c1f1ac
-- title:
--   Cusp Sub: is Self Dual By of iso
-- statement:
--   The Cusp Sub construction uses the is Self Dual By of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RDual2.lean#L264-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RDual2.lean#L264-L290

import Mathlib
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_4e.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RInv2
import Definitions.hex_b7.hex_e2.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_AntisymmetrizedProductEqFactorialSmulQdet
import Definitions.hex_f4.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RDual2
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_4a.hex_68.Thm_UpperTheory_V_TR_CuspSub_HasSat_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.CuspRep Formalism.L2.Host
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.TR
open InvT
variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {a : ℕ}
open UpperTheory.V.TR.CuspSub
variable (π : CuspSub E a)
variable {π} {π' : CuspSub E a}

theorem UpperTheory.V.TR.CuspSub.isSelfDualBy_of_iso {χ : HChar E} (B : π.V →ₗ[ℂ] π.V →ₗ[ℂ] ℂ) (h1 : ∀ φ, (∀ ψ, B φ ψ = 0) → φ = 0)
    (h2 : ∀ ψ, (∀ φ, B φ ψ = 0) → ψ = 0)
    (hf : ∀ k φ ψ, B (π.op (.fin k) φ) (π.op (.fin (invT a (Af E) k)) ψ) = B φ ψ)
    (hc : ∀ k φ ψ, B (π.op (.cpt k) φ) (π.op (.cpt k) ψ) = B φ ψ)
    (hl : ∀ X φ ψ, B (π.op (.lie X) φ) ψ + B φ (π.op (.lie (toL (-(Matrix.of X)ᵀ))) ψ) = 0)
    (h : π.Iso (π.dual.twist χ)) : π.IsSelfDualBy χ := by sorry

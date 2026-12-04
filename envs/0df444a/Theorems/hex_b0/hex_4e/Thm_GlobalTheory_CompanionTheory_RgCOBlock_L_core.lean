-- Prove2me | Theorems.hex_b0.hex_4e.Thm_GlobalTheory_CompanionTheory_RgCOBlock_L_core
-- name    : GlobalTheory.CompanionTheory.RgCOBlock.L_core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:19:43.745964+00:00
-- url     : https://prove2.me/theorems/b04e3a33-ff9c-50b6-9048-e555b9d98637
-- title:
--   Rg COBlock: L core
-- statement:
--   The Rg COBlock construction uses the L core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SubChar.lean#L48-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SubChar.lean#L48-L161

import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_ca.hex_12.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteTypeAlgebraCommonEigencharacterStatement
import Definitions.hex_74.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantCoefficientsExpansionStatement
import Definitions.hex_76.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CapelliPolynomialPermutationMatchStatement
import Definitions.hex_fb.hex_b7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SumOfLevelSizesEqStatement
import Definitions.hex_18.hex_66.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardBlocksLevelSumStatement
import Definitions.hex_3a.hex_ef.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CenterActionCommutesLeviDifferenceStatement
import Definitions.hex_83.hex_28.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionPreservesSupportDegreeStatement
import Definitions.hex_a1.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundaryStatement
import Definitions.hex_bb.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionIsGlRepresentationStatement
import Definitions.hex_4d.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HighestWeightClassBoundaryAndWeightStatement
import Definitions.hex_2a.hex_34.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FreeAlgebraActionOnSubquotientStatement
import Definitions.hex_ca.hex_dd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LevelWeightSumBoundStatement
import Definitions.hex_62.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SubChar
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgCOBlock
open Finset Polynomial
open Formalism.REAL (GlRel KHighest IsWeight qdet Tm qminor)
open CompanionTheory.D.LK (Pos Cn ann cre lift bd cpt allT wt ev)
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec

theorem GlobalTheory.CompanionTheory.RgCOBlock.L_core : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (t : W) (M : ℕ) (d : Fin M → ℕ)
    (B : ∀ i, Fin (d i) → Fin (d i) → Module.End ℂ W) (s : Fin M → ℂ) (n : ℕ) (χ : Fin n → ℂ) (τ : Fin M → ℂ),
    t ≠ 0 → (∀ i, GlRel (B i)) → (∀ i j, i ≠ j → ∀ p q r v, Commute (B i p q) (B j r v)) →
    (∀ Y : ℂ, (List.ofFn fun i => qdet (B i) (Y + s i)).prod = Formalism.QuantumDeterminants.capP χ Y • (1 : Module.End ℂ W)) →
    (∀ i, (∑ p, B i p p) t = τ i • t) →
    ∃ P : Fin M → ℂ[X], (∀ i, (P i).Monic ∧ (P i).natDegree = d i ∧
        (P i).nextCoeff = τ i - (d i : ℂ) * ((d i : ℂ) - 1) / 2) ∧
      ∀ Y : ℂ, ∏ i, (P i).eval (Y + s i) = Formalism.QuantumDeterminants.capP χ Y := by sorry

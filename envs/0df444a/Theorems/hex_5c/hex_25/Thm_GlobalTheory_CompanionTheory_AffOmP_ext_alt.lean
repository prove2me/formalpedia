-- Prove2me | Theorems.hex_5c.hex_25.Thm_GlobalTheory_CompanionTheory_AffOmP_ext_alt
-- name    : GlobalTheory.CompanionTheory.AffOmP.ext_alt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:17:17.752158+00:00
-- url     : https://prove2.me/theorems/5c2502d6-fcae-5386-b109-c08a2ea8c7ea
-- title:
--   Aff Om P: ext alt
-- statement:
--   The Aff Om P construction uses the ext alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AffineFormsOfFormUniqueness.lean#L122-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AffineFormsOfFormUniqueness.lean#L122-L182

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_c0.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DFormMem
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Definitions.hex_09.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAdd
import Definitions.hex_e5.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormFrame
import Definitions.hex_08.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormLocalOfFrame
import Definitions.hex_2a.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormVanishOfFrame
import Definitions.hex_a8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedVanishing
import Definitions.hex_3a.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolynomialTransfer
import Definitions.hex_35.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineFormsOfFormUniqueness
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AffOmP

theorem GlobalTheory.CompanionTheory.AffOmP.ext_alt {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {H : Type 1} [AddCommGroup H] [Module K H] {d a : ℕ}
    (b : Module.Basis (Fin d) A Ω[A⁄K]) (Cl : (Fin a → Fin d) → A →ₗ[K] H)
    (h0 : ∀ I, ¬ Function.Injective I → Cl I = 0)
    (hs : ∀ (I : Fin a → Fin d) (π : Equiv.Perm (Fin a)) (x : A), Cl (I ∘ π) x = (Equiv.Perm.sign π : ℤ) • Cl I x)
    (hb : Function.Bijective fun x : Idx a d → A => ∑ J : Idx a d, Cl J.1 (x J)) :
    ∃ e : Om K A a ≃ₗ[K] H, ∀ (I : Fin a → Fin d) (x : A), e (x • exteriorPower.ιMulti A a (b ∘ I)) = Cl I x := by sorry

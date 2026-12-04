-- Prove2me | Theorems.hex_9c.hex_f4.Thm_GlobalTheory_CompanionTheory_ChartBijOf_loc_iso
-- name    : GlobalTheory.CompanionTheory.ChartBijOf.loc_iso
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T12:45:53.293862+00:00
-- url     : https://prove2.me/theorems/9cf481b7-12bb-5f9a-a555-25dd6c7e956d
-- title:
--   Chart Bij Of: loc iso
-- statement:
--   The Chart Bij Of construction uses the loc iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterEqBasicOpen.lean#L249-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterEqBasicOpen.lean#L249-L261

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartBijOf
open CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT

theorem GlobalTheory.CompanionTheory.ChartBijOf.loc_iso (hA : AffOm) (hR : AffRel) (K : Type) [Field K] [CharZero K] (W Z : Scheme.{0}) (q : Z ⟶ Spec (CommRingCat.of K))
    (i : W ⟶ Z) [IsClosedImmersion i] (hQ : Cosieve (On q i)) (V : Z.Opens) (d d' : ℕ) (c : Nonempty (Coord q V d))
    (c' : Nonempty (Coord (i ≫ q) (i ⁻¹ᵁ V) d')) (a : ℕ) {B : Type} [CommRing B] [Algebra K B] (I : Ideal B)
    (β : B ≃ₐ[K] Sec q V) (hI : I.map β = (show Ideal (Sec q V) from RingHom.ker (i.app V).hom))
    {M : Type} [AddCommGroup M] [Module K M] (eP : M ≃ₗ[K] relOm K I a) :
    ∃ e : Om K (Sec q V) a →ₗ[K] HV q V a a, IsOm q V a e ∧ (∀ j, j ≠ a → Subsingleton ((RC (G q a) (inU q V) hQ).H j)) ∧
      Function.Injective ((incl (G q a) (inU q V) hQ).mapH a) ∧
      ∃ E : M ≃ₗ[K] (RC (G q a) (inU q V) hQ).H a,
        ∀ y, (incl (G q a) (inU q V) hQ).mapH a (E y) = e (omMap (β : B →ₐ[K] Sec q V) a (eP y : Om K B a)) := by sorry

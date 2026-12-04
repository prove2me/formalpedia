-- Prove2me | Theorems.hex_d9.hex_64.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemCmp_cmp_coef
-- name    : GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp.cmp_coef
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:42:09.651591+00:00
-- url     : https://prove2.me/theorems/d9645458-2af9-5efa-a4f3-41497b5982cb
-- title:
--   Coef Mem Cmp: cmp coef
-- statement:
--   The Coef Mem Cmp construction uses the cmp coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BasicOpenRsLe.lean#L241-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BasicOpenRsLe.lean#L241-L306

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_9f.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpen
import Definitions.hex_3f.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormSumRepresentativeLift
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Definitions.hex_4e.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedClassRepresentative
import Definitions.hex_0c.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDerivationExt
import Definitions.hex_bd.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLocalFrameOfCoords
import Definitions.hex_2d.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinorGroupMul
import Definitions.hex_52.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TaylorOfLocalFrame
import Definitions.hex_a5.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasicOpenRsLe
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeLocal GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp

theorem GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp.cmp_coef : ∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (s : ℕ) {W U : X.Opens} (hWU : W ≤ U) {d e : ℕ}
    (tW : Fin d → Γ(X, W)) (tU : Fin e → Γ(X, U)) (EW : Frame (sP (KS q s {W})) d) (εW : Γ(X, W) ≃+* (sP (KS q s {W})).A.obj EW.D),
    IsLoc q s tW EW εW → ∀ (EU : Frame (sP (KS q s {U})) e) (εU : Γ(X, U) ≃+* (sP (KS q s {U})).A.obj EU.D), IsLoc q s tU EU εU →
    ∀ (p : Fin d → Γ(X, W) → Γ(X, W)), Taylor (sFil (KS q s {W})) EW (fun k x => εW (p k (εW.symm x))) →
    ∀ (σW : ∀ T, EW.D ⟶ T) (σU : ∀ T, EU.D ⟶ T) (m : ℕ) (r : ℤ), r = m → m + 1 ≤ s →
    ∀ (ξ : HQ (KS q s {W}) r (r + 1) m) (y : Idx m d → Γ(X, W)) (z : Idx m e → Γ(X, U)),
      CrystallineSemistableComparison.Pb.Rep (sFil (KS q s {W}) r) (sFil (KS q s {W}) (r + 1)) (fun u => ∑ I : Idx m d, EW.form σW I.1 (εW (y I)) u) ξ →
      CrystallineSemistableComparison.Pb.Rep (sFil (KS q s {W}) r) (sFil (KS q s {W}) (r + 1))
        (fun u => ∑ L : Idx m e, EU.form σU L.1 (εU (z L)) (u ⋙ ObjectProperty.ιOfLE (ks_le q s hWU))) ξ →
      ∀ I, y I = ∑ L : Idx m e, rs hWU (z L) * (Matrix.of fun k l => p (I.1 k) (rs hWU (tU (L.1 l)))).det := by sorry

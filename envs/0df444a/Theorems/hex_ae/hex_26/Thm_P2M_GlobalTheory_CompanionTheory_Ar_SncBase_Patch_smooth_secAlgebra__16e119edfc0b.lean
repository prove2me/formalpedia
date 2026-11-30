-- Prove2me | Theorems.hex_ae.hex_26.Thm_P2M_GlobalTheory_CompanionTheory_Ar_SncBase_Patch_smooth_secAlgebra__16e119edfc0b
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_SncBase_Patch_smooth_secAlgebra__16e119edfc0b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:58:22.610661+00:00
-- url     : https://prove2.me/theorems/ae26ba32-8a60-5dcf-9fde-7b99eb7fba01
-- title:
--   P2 M Global Theory Companion Theory Ar Snc Base Patch smooth sec Algebra  16e119edfc0b: P2 M Global Theory Companion Theory Ar Snc Base Patch smooth sec Algebra  16e119edfc0b
-- statement:
--   The P2 M Global Theory Companion Theory Ar Snc Base Patch smooth sec Algebra  16e119edfc0b construction uses the P2 M Global Theory Companion Theory Ar Snc Base Patch smooth sec Algebra  16e119edfc0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncPatchAtEachComponent.lean#L154-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncPatchAtEachComponent.lean#L154-L160

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_34.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartOfSmoothCoords
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_77.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPatchAtEachComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Patch
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]

theorem P2M_GlobalTheory_CompanionTheory_Ar_SncBase_Patch_smooth_secAlgebra__16e119edfc0b {F : Type} [Field F] {Z : Scheme.{0}} (g : Z ⟶ Sp F) (e : ℕ)
    (hsm : SmoothOfRelativeDimension e g) {D : Z.Opens} (hD : IsAffineOpen D) :
    @Algebra.Smooth F _ Γ(Z, D) _ (ReciprocityTheory.ChartRestriction.G.Geo.ResK.secAlgebra g D) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«SncBase».«Patch».«smooth_secAlgebra'» := P2M_GlobalTheory_CompanionTheory_Ar_SncBase_Patch_smooth_secAlgebra__16e119edfc0b

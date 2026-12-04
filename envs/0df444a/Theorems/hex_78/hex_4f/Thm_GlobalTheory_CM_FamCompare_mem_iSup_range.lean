-- Prove2me | Theorems.hex_78.hex_4f.Thm_GlobalTheory_CM_FamCompare_mem_iSup_range
-- name    : GlobalTheory.CM.FamCompare.mem_iSup_range
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:02:20.111496+00:00
-- url     : https://prove2.me/theorems/784fa92e-49d4-589b-987b-b9a8125fabb7
-- title:
--   Fam Compare: mem i Sup range
-- statement:
--   The Fam Compare construction uses the mem i Sup range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/PrincipalRootReZeroImSq.lean#L568-L575
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/PrincipalRootReZeroImSq.lean#L568-L575

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_EllipticFibrePrincipalData
import Definitions.hex_4a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKroneckerCharIff
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsEtaMeanOfIsKroneckerChar
import Definitions.hex_3a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConjAction
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Definitions.hex_24.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_T2SpacePtsOverOfIsSeparated
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsDerivAt0NotIsDerivAlong
import Definitions.hex_78.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalRootReZeroImSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.FamCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
open scoped TensorProduct
variable {D₁ D₂ D : Datum H} {p q : ℕ} {lp : Fin p → (D₁.La →ₗ[𝓞 E] D.La)} {lm : Fin q → (D₂.La →ₗ[𝓞 E] D.La)}
  {hp : Fin p → 𝓞 E} {hm : Fin q → 𝓞 E} {Λ : ℝ}

theorem GlobalTheory.CM.FamCompare.mem_iSup_range {O M N : Type} [CommRing O] [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N] {n : ℕ}
    (f : Fin n → (N →ₗ[O] M)) {a : M} (h : a ∈ ⨆ j, LinearMap.range (f j)) : ∃ x : Fin n → N, a = ∑ j, f j (x j) := by sorry

-- Prove2me | Theorems.hex_b1.hex_31.Thm_GlobalTheory_CompanionTheory_SphTheta_InertAsm_val_eq
-- name    : GlobalTheory.CompanionTheory.SphTheta.InertAsm.val_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:24:05.587835+00:00
-- url     : https://prove2.me/theorems/b131ad27-7149-5a2e-bfb3-80b3462f8700
-- title:
--   Inert Asm: val eq
-- statement:
--   The Inert Asm construction uses the val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrdEqZeroOfModulusEqOne.lean#L104-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrdEqZeroOfModulusEqOne.lean#L104-L143

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_ae.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdEqZeroOfModulusEqOne
import Theorems.hex_3d.hex_21.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_modulus_algebraMap
import Theorems.hex_e1.hex_1d.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_modulus_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.InertAsm
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E]
  [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)]
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep (modulus_norm modulus_algebraMap)

theorem GlobalTheory.CompanionTheory.SphTheta.InertAsm.val_eq {χ : AddChar F Circle} {η : Fˣ →* ℂˣ} {c : Eˣ →* ℂˣ} (hχ : Ad3.IsStd χ)
    (hη : ∀ a, ((η a : ℂˣ) : ℂ) = GL2LocalData.nsg E (a : F)) (hηu : IsUnramifiedChar η)
    (hc : IsUnramifiedChar c) {g g' : GL (Fin 2) F} {t t' : Eˣ}
    (ht : Algebra.norm F (t : E) = (g.val).det) (ht' : Algebra.norm F (t' : E) = (g'.val).det)
    (hm0 : mRow g ≠ 0) (hm0' : mRow g' ≠ 0)
    (hdet : modulus (g'.val).det = modulus (g.val).det)
    (hmm : modulus (mRow g') = modulus (mRow g))
    (hx : modulus (g.val).det ≤ modulus (mRow g) ^ 2 → xRow g' - xRow g ∈ 𝒪[F]) :
    val χ c g' t' = val (E := E) χ c g t := by sorry

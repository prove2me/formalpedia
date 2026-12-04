-- Prove2me | Theorems.hex_65.hex_40.Thm_GlobalTheory_CompHt_isChowFormInt_basis
-- name    : GlobalTheory.CompHt.isChowFormInt_basis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:21:19.519045+00:00
-- url     : https://prove2.me/theorems/654059e0-9f66-51fa-8f5a-23487a7dca3c
-- title:
--   Comp Ht: is Chow Form Int basis
-- statement:
--   The Comp Ht construction uses the is Chow Form Int basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AevalEqZeroOfMemConeIdeal.lean#L180-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AevalEqZeroOfMemConeIdeal.lean#L180-L187

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHt
open MvPolynomial NumberField Module Filter Topology GlobalTheory.ChowHt
open scoped ENNReal
variable {K V Ω : Type} [Field K] [AddCommGroup V] [Module K V] [Field Ω] [Algebra K Ω]

theorem GlobalTheory.CompHt.isChowFormInt_basis (ev : V →ₗ[K] Ω) {N N' : ℕ} (b : Basis (Fin N) K V) (b' : Basis (Fin N') K V) {D δ : ℕ}
    {f : MvPolynomial (Fin (D + 1) × Fin N) K} (hf : IsChowFormInt (imageIdeal ev b) D δ f) :
    IsChowFormInt (imageIdeal ev b') D δ (linSubst (b.toMatrix b') f) := by sorry

-- Prove2me | Theorems.hex_b8.hex_2c.Thm_P2M_GlobalTheory_EtC_PsiModel_psiC___e2f718073262
-- name    : P2M_GlobalTheory_EtC_PsiModel_psiC___e2f718073262
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:50:46.867747+00:00
-- url     : https://prove2.me/theorems/b82cb764-acad-5c3c-b120-c17073238b25
-- title:
--   P2 M Global Theory Et C Psi Model psi C   e2f718073262: P2 M Global Theory Et C Psi Model psi C   e2f718073262
-- statement:
--   The P2 M Global Theory Et C Psi Model psi C   e2f718073262 construction uses the P2 M Global Theory Et C Psi Model psi C   e2f718073262 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCochainMapOfFibreCocyclePairing.lean#L171-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCochainMapOfFibreCocyclePairing.lean#L171-L185

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_ba.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainMapOfFibreCocyclePairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PsiModel
variable {R : Type} [CommRing R]
variable {q N : ℕ}
variable {I₁ I₂ K : Cx R} (μ : Pair I₁ I₂ K) {n : ℤ} (z : Cochain ((chains R).obj (fibQ q N)) I₂ n)

theorem P2M_GlobalTheory_EtC_PsiModel_psiC___e2f718073262 (hn : Even n) (hz : δ n (n + 1) z = 0) : δ n (n + 1) (psiC μ z) = 0 := by sorry

alias «GlobalTheory».«EtC».«PsiModel».«psiC_δ» := P2M_GlobalTheory_EtC_PsiModel_psiC___e2f718073262

-- Prove2me | Theorems.hex_d2.hex_2f.Thm_GlobalTheory_Cyc_Decomp_evEmb_eq_sum
-- name    : GlobalTheory.Cyc.Decomp.evEmb_eq_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:41:00.878662+00:00
-- url     : https://prove2.me/theorems/d22fe05b-1bae-50ec-8a03-bc6b30ec9ddb
-- title:
--   Decomp: ev Emb eq sum
-- statement:
--   The Decomp construction uses the ev Emb eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KapIdemMemInC.lean#L33-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KapIdemMemInC.lean#L33-L48

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeAlgebraMapOC
import Definitions.hex_aa.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KapIdemMemInC
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.Decomp TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.Decomp
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Cyc.Decomp.evEmb_eq_sum {LL : FinExt l} {f : ℕ} (o : Module.Basis (Fin f) ℤ_[l] ↥(OL LL))
    (τ : ↥LL.1 →ₐ[ℚ_[l]] Om l) (ev : OCO LL →+* PadicComplex l)
    (hev : ∀ (c : OC l) (a : ↥(OL LL)),
      ev (c ⊗ₜ[ℤ_[l]] a) = (c : PadicComplex l) * algebraMap (Om l) (PadicComplex l) (τ (a : ↥LL.1)))
    (x : OCO LL) :
    ev x = ∑ k, kap o x k * algebraMap (Om l) (PadicComplex l) (τ (o k : ↥LL.1)) := by sorry

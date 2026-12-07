-- Prove2me | Theorems.hex_ab.hex_0a.Thm_GlobalTheory_FinZeta_AbsConv_glSum
-- name    : GlobalTheory.FinZeta.AbsConv.glSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:33:00.829774+00:00
-- url     : https://prove2.me/theorems/ab0a8d14-a41b-5ce6-a57c-81ffb68ce25f
-- title:
--   Abs Conv: gl Sum
-- statement:
--   The Abs Conv construction uses the gl Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocalZetaSumsAbsolutelyConvergentUniform.lean#L57-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocalZetaSumsAbsolutelyConvergentUniform.lean#L57-L70

import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_10.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoExcludedParameterOfLiftParameters
import Definitions.hex_5e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoOneOfSummable
import Definitions.hex_cd.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSatVecUOfDiag
import Definitions.hex_be.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumNormSphericalZetaKernelGLTrivialRepStatement
import Definitions.hex_7b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormGLZetaSumTrivialParameterSubOneLeStatement
import Definitions.hex_73.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumNormSphericalZetaKernelUnramifiedUnitaryStatement
import Definitions.hex_ae.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormUnitaryZetaSumTrivialBoundSubOneLeStatement
import Definitions.hex_21.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalZetaSumsAbsolutelyConvergentUniform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinZeta GlobalTheory.FinZeta.AbsConv

theorem GlobalTheory.FinZeta.AbsConv.glSum : GlobalTheory.Published.UnramifiedDoublingGL → ∀ (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (r t : ℕ), r + 5 ≤ t → ∀ (z : ℂˣ) (φ : GL (Fin r) (w.adicCompletion E) → ℂ), ‖(z : ℂ)‖ = 1 → KerGL w (r + t) z φ → ∃ A : ℝ, HasSum (fun a : GL (Fin r) (w.adicCompletion E) ⧸ KGL w r => ‖φ a.out‖) A ∧ |A - 1| ≤ 27 ^ r * ((qV E w : ℝ) ^ 2)⁻¹ := by sorry

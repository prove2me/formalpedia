-- Prove2me | Theorems.hex_96.hex_5d.Thm_GlobalTheory_AdelicU_Supp_isSplitIdem_iff_exists
-- name    : GlobalTheory.AdelicU.Supp.isSplitIdem_iff_exists
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:24:55.625944+00:00
-- url     : https://prove2.me/theorems/965d4f0a-8f28-59df-b670-42b47f8719df
-- title:
--   Supp: is Split Idem iff exists
-- statement:
--   The Supp construction uses the is Split Idem iff exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EqPlaceIdemOfIsPrimeIdem.lean#L236-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EqPlaceIdemOfIsPrimeIdem.lean#L236-L240

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.Supp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
variable {σ}
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult GlobalTheory.IdemModTwo
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D) {v : HeightOneSpectrum (𝓞 D.host.F)}

theorem GlobalTheory.AdelicU.Supp.isSplitIdem_iff_exists {e : AE D} : IsSplitIdem D e ↔
    ∃ (v : HeightOneSpectrum (𝓞 D.host.F)) (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v),
      e = splitIdemAd (isCMExt_host D) τ := by sorry

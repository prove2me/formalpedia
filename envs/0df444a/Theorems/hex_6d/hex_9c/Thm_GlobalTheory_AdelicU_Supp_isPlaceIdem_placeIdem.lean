-- Prove2me | Theorems.hex_6d.hex_9c.Thm_GlobalTheory_AdelicU_Supp_isPlaceIdem_placeIdem
-- name    : GlobalTheory.AdelicU.Supp.isPlaceIdem_placeIdem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:24:41.579336+00:00
-- url     : https://prove2.me/theorems/6d9c36b9-c13d-513a-b064-c64ecbb44ad8
-- title:
--   Supp: is Place Idem place Idem
-- statement:
--   The Supp construction uses the is Place Idem place Idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EqPlaceIdemOfIsPrimeIdem.lean#L143-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EqPlaceIdemOfIsPrimeIdem.lean#L143-L144

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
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

theorem GlobalTheory.AdelicU.Supp.isPlaceIdem_placeIdem (D : D7) (v : HeightOneSpectrum (𝓞 D.host.F)) : IsPlaceIdem D v (placeIdem v) := by sorry

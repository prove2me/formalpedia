-- Prove2me | Theorems.hex_98.hex_11.Thm_GlobalTheory_DatumLaw_comp_inv
-- name    : GlobalTheory.DatumLaw.comp_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:44:27.149366+00:00
-- url     : https://prove2.me/theorems/98114ca3-9126-56fb-8c27-9f118f03c897
-- title:
--   Datum Law: comp inv
-- statement:
--   The Datum Law construction uses the comp inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L646-L648
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L646-L648

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
omit [NumberField E] [StarRing E]

theorem GlobalTheory.DatumLaw.comp_inv {a b : ℕ} (g : Sp E a ≃ₗ[E] Sp E a) (x : HomE E a b) :
    (x ∘ₗ g.toLinearMap) ∘ₗ (g⁻¹ : Sp E a ≃ₗ[E] Sp E a).toLinearMap = x := by sorry

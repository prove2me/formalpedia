-- Prove2me | Theorems.hex_57.hex_db.Thm_GlobalTheory_SSComplement_diagM_ss
-- name    : GlobalTheory.SSComplement.diagM_ss
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:14:10.868121+00:00
-- url     : https://prove2.me/theorems/57dbc458-43b1-5b45-910a-a03f356e3371
-- title:
--   SSComplement: diag M ss
-- statement:
--   The SSComplement construction uses the diag M ss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharpolyFactorizationSemisimple.lean#L54-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharpolyFactorizationSemisimple.lean#L54-L67

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_c0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolarizedGaloisRep
import Definitions.hex_5d.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SecondClosedOfFirstClosed
import Definitions.hex_51.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyFactorizationSemisimple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.SSComplement
variable {Γ k : Type} [Group Γ] [Field k]

theorem GlobalTheory.SSComplement.diagM_ss : ∀ {t : ℕ} (χ : Fin t → Γ →* kˣ), IsSSRep (diagM χ).toHomUnits
  := by sorry

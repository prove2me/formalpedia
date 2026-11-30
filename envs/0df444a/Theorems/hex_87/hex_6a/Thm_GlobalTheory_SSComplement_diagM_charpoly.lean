-- Prove2me | Theorems.hex_87.hex_6a.Thm_GlobalTheory_SSComplement_diagM_charpoly
-- name    : GlobalTheory.SSComplement.diagM_charpoly
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:42:05.169705+00:00
-- url     : https://prove2.me/theorems/876a28a4-0b99-54c8-a783-c4d7d78bc12b
-- title:
--   SSComplement: diag M charpoly
-- statement:
--   The SSComplement construction uses the diag M charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharpolyFactorizationSemisimple.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharpolyFactorizationSemisimple.lean#L69-L71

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

theorem GlobalTheory.SSComplement.diagM_charpoly {t : ℕ} (χ : Fin t → Γ →* kˣ) (g : Γ) :
    (diagM χ g).charpoly = ∏ c, (X - C ((χ c g : kˣ) : k)) := by sorry

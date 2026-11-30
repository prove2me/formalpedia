-- Prove2me | Theorems.hex_6e.hex_54.Thm_GlobalTheory_UnRep_StdInhab_w_norm
-- name    : GlobalTheory.UnRep.StdInhab.w_norm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:43:46.276984+00:00
-- url     : https://prove2.me/theorems/6e543b4a-19bc-530a-b005-26bdd05d66d4
-- title:
--   Std Inhab: w norm
-- statement:
--   The Std Inhab construction uses the w norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/StandardHermitianFormHostFieldInhabitant.lean#L47-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/StandardHermitianFormHostFieldInhabitant.lean#L47-L55

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_25.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StandardHermitianFormHostFieldInhabitant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.UnRep GlobalTheory.UnRep.StdInhab
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.UnRep.StdInhab.w_norm (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) :
    ∃ m : ℕ, 2 ≤ m ∧ H.w0 * H.bar H.w0 = (m : 𝓞 E) := by sorry

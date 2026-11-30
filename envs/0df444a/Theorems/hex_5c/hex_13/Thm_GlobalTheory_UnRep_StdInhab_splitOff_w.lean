-- Prove2me | Theorems.hex_5c.hex_13.Thm_GlobalTheory_UnRep_StdInhab_splitOff_w
-- name    : GlobalTheory.UnRep.StdInhab.splitOff_w
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:12:00.711897+00:00
-- url     : https://prove2.me/theorems/5c13898d-f7ea-5fe0-aac1-613609313c84
-- title:
--   Std Inhab: split Off w
-- statement:
--   The Std Inhab construction uses the split Off w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/StandardHermitianFormHostFieldInhabitant.lean#L102-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/StandardHermitianFormHostFieldInhabitant.lean#L102-L107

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

theorem GlobalTheory.UnRep.StdInhab.splitOff_w (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) : SplitOff (IsCMField.complexConj E) 1 H.w0 := by sorry

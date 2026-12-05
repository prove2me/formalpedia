-- Prove2me | Theorems.hex_8f.hex_92.Thm_GlobalTheory_LvT_WtSign_signLaw_of_inAt
-- name    : GlobalTheory.LvT.WtSign.signLaw_of_inAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:52:58.449154+00:00
-- url     : https://prove2.me/theorems/8f92cd42-9368-582a-9325-139e21703616
-- title:
--   Wt Sign: sign Law of in At
-- statement:
--   The Wt Sign construction uses the sign Law of in At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EFirstGeOfULastNonpos.lean#L204-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EFirstGeOfULastNonpos.lean#L204-L229

import Mathlib
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyThickCardLeCyclicOrder
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (tops)
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.WtSign
variable {D : D7} {u : D.what₂.Word}
open GlobalTheory.Mem.Num

theorem GlobalTheory.LvT.WtSign.signLaw_of_inAt (C : Formalism.MainNotions.Inhab.FC) (s : Scale) {R : Ranks} (H : Host R) (a b : R.A → ℤ) (δ : ℕ → Bool)
    (hb : ∀ t ∈ H.TT, 0 ≤ b t) {ι : Type} (g : ι → R.GG) (hc : ι → HCParam R)
    (h : ∀ τ, ∃ h : (inAt C s H a b δ (g τ)).OK R, hc τ = (inAt C s H a b δ (g τ)).hc R h) :
    SignLaw hc fun τ => g τ ∈ H.topPlaces := by sorry

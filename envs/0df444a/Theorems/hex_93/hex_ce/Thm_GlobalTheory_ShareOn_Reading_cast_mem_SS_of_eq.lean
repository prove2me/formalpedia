-- Prove2me | Theorems.hex_93.hex_ce.Thm_GlobalTheory_ShareOn_Reading_cast_mem_SS_of_eq
-- name    : GlobalTheory.ShareOn.Reading.cast_mem_SS_of_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T15:41:56.99778+00:00
-- url     : https://prove2.me/theorems/93ce88c7-257b-5fb3-8494-a143c2e1e27e
-- title:
--   Reading: cast mem SS of eq
-- statement:
--   The Reading construction uses the cast mem SS of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UsedRunCuspFormReadingMemModelCuspForms.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UsedRunCuspFormReadingMemModelCuspForms.lean#L9-L16

import Definitions.hex_f9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtEmbedding
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UsedRunCuspFormReadingMemModelCuspForms
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.CovTop Formalism.L2.Pj GlobalTheory.FormTies GlobalTheory.Shares GlobalTheory.ShareOn GlobalTheory.ShareOn.Reading
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShareOn GlobalTheory.ShareOn.Reading

theorem GlobalTheory.ShareOn.Reading.cast_mem_SS_of_eq {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X Y : Data E r} (hXY : X = Y)
    (hΨ : X.Ψ = Y.Ψ) {la : Wt Y.Ψ r} {la' : Wt X.Ψ r}
    (hla : ∀ τ (h1 : τ ∈ X.Ψ) (h2 : τ ∈ Y.Ψ) a, la' ⟨τ, h1⟩ a = la ⟨τ, h2⟩ a) {G : Frame Y.Ψ r → ℂ}
    (hG : G ∈ Y.SS la) : (fun x => G (castFrame hΨ x)) ∈ X.SS la' := by sorry

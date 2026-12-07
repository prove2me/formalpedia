-- Prove2me | Theorems.hex_9a.hex_c2.Thm_P2M_PositivityTheory_SiegelWeilFormula_herm_smul_one__bf1e1fd8fa55
-- name    : P2M_PositivityTheory_SiegelWeilFormula_herm_smul_one__bf1e1fd8fa55
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:56:58.562842+00:00
-- url     : https://prove2.me/theorems/9ac2f4fc-ee33-5954-8368-6290e7aef421
-- title:
--   P2 M Positivity Theory Siegel Weil Formula herm smul one  bf1e1fd8fa55: P2 M Positivity Theory Siegel Weil Formula herm smul one  bf1e1fd8fa55
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula herm smul one  bf1e1fd8fa55 construction uses the P2 M Positivity Theory Siegel Weil Formula herm smul one  bf1e1fd8fa55 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalWeilOperators/Assemble.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalWeilOperators/Assemble.lean#L101-L103

import Definitions.hex_2d.hex_d2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_OmSch
import Definitions.hex_47.hex_1f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_StepNM
import Definitions.hex_88.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_StepW
import Definitions.hex_9b.hex_ae.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_NbarConj
import Definitions.hex_22.hex_06.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_Decomp
import Definitions.hex_ed.hex_44.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_Assemble
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical
open NumberField MeasureTheory GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_herm_smul_one__bf1e1fd8fa55 {n : ℕ} (t : ℝ) :
    ((t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ = (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«herm_smul_one'» := P2M_PositivityTheory_SiegelWeilFormula_herm_smul_one__bf1e1fd8fa55

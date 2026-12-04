-- Prove2me | Theorems.hex_ad.hex_b4.Thm_P2M_GlobalTheory_EntryBridge_valuation_one__fd6d5af38ec8
-- name    : P2M_GlobalTheory_EntryBridge_valuation_one__fd6d5af38ec8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:57:11.135252+00:00
-- url     : https://prove2.me/theorems/adb4a300-a13a-5f13-9ade-706bf7e50be8
-- title:
--   P2 M Global Theory Entry Bridge valuation one  fd6d5af38ec8: P2 M Global Theory Entry Bridge valuation one  fd6d5af38ec8
-- statement:
--   The P2 M Global Theory Entry Bridge valuation one  fd6d5af38ec8 construction uses the P2 M Global Theory Entry Bridge valuation one  fd6d5af38ec8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IdentityCosetEntryProportionalColumnDatum.lean#L88-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IdentityCosetEntryProportionalColumnDatum.lean#L88-L112

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_93.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingIntegralEqFiniteSumOverNumberFieldStatement
import Definitions.hex_35.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelTestFunctionsAgreeRationalPointsStatement
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizerStatement
import Definitions.hex_60.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdentityCosetEntryProportionalColumnDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.EntryBridge
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem P2M_GlobalTheory_EntryBridge_valuation_one__fd6d5af38ec8 (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) :
    LocE.vP P q (1 : E) = 0 := by sorry

alias «GlobalTheory».«EntryBridge».«valuation_one₂» := P2M_GlobalTheory_EntryBridge_valuation_one__fd6d5af38ec8

-- Prove2me | Theorems.hex_52.hex_74.Thm_P2M_GlobalTheory_PackLoc_inUJ_mul__d3959628a70e
-- name    : P2M_GlobalTheory_PackLoc_inUJ_mul__d3959628a70e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:29:38.399893+00:00
-- url     : https://prove2.me/theorems/5274bca3-0123-5a71-ab17-c58044a71a8f
-- title:
--   P2 M Global Theory Pack Loc in UJ mul  d3959628a70e: P2 M Global Theory Pack Loc in UJ mul  d3959628a70e
-- statement:
--   The P2 M Global Theory Pack Loc in UJ mul  d3959628a70e construction uses the P2 M Global Theory Pack Loc in UJ mul  d3959628a70e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TranslatedMatrixCoefficientInAdaptedFrame.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TranslatedMatrixCoefficientInAdaptedFrame.lean#L16-L24

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_16.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_Adapted
import Definitions.hex_67.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameter
import Definitions.hex_c2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbLEqEmbOptL
import Definitions.hex_1c.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslatedMatrixCoefficientInAdaptedFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PackLoc

theorem P2M_GlobalTheory_PackLoc_inUJ_mul__d3959628a70e {n : ℕ} {ε : Fin n → Bool} {a b : Matrix (Fin n) (Fin n) ℂ}
    (ha : a ∈ Formalism.MainNotions.S.UJset ε) (hb : b ∈ Formalism.MainNotions.S.UJset ε) : a * b ∈ Formalism.MainNotions.S.UJset ε := by sorry

alias «GlobalTheory».«PackLoc».«inUJ_mul'» := P2M_GlobalTheory_PackLoc_inUJ_mul__d3959628a70e

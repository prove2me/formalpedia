-- Prove2me | Theorems.hex_90.hex_96.Thm_GlobalTheory_RunDepth_Model_exists_runTie
-- name    : GlobalTheory.RunDepth.Model.exists_runTie
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:42:37.72936+00:00
-- url     : https://prove2.me/theorems/9096b134-490d-5b5c-baff-9c0e09f29215
-- title:
--   Model: exists run Tie
-- statement:
--   The Model construction uses the exists run Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/NotRunTiesZeroSteps.lean#L186-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/NotRunTiesZeroSteps.lean#L186-L198

import Mathlib
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_f9.hex_69.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniqC
import Definitions.hex_5e.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Jets_NotRunTiesZeroSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunDepth GlobalTheory.RunDepth.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {D : D7} {L : SizeData₂ D} {Pm : ParameterChoice' D L}

theorem GlobalTheory.RunDepth.Model.exists_runTie (T : Core D) (EX : ErrX D) (Tp : ParamsT D L Pm) (hK : DV.KapDef D)
    {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
    (O : OnObj S P oc) (ι : Bs.J → ℕ) (hι : ∀ j, InR D (ι j)) :
    letI := Formalism.MainNotions.ModuliIntegralCharts.H1.GaugeR.barStar T.Q.H
    letI := (intMap T).toAlgebra
    haveI := intMap_integral T
    letI := (hostMap D).toAlgebra
    RunTie T EX Tp hK (retie T EX Tp hK O ι) ι := by sorry

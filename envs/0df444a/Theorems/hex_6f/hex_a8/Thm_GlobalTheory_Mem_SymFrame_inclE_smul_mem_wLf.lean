-- Prove2me | Theorems.hex_6f.hex_a8.Thm_GlobalTheory_Mem_SymFrame_inclE_smul_mem_wLf
-- name    : GlobalTheory.Mem.SymFrame.inclE_smul_mem_wLf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:40:21.48524+00:00
-- url     : https://prove2.me/theorems/6fa85977-2bd5-5b79-a386-e928ace16dd0
-- title:
--   Sym Frame: incl E smul mem w Lf
-- statement:
--   The Sym Frame construction uses the incl E smul mem w Lf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MatrixModPlaceBasisChangeEqConj.lean#L63-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MatrixModPlaceBasisChangeEqConj.lean#L63-L79

import Mathlib
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemUnipSymBc
import Definitions.hex_0b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MatrixModPlaceBasisChangeEqConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SymFrame
variable {D : D7} (X : HidaSetting D)

theorem GlobalTheory.Mem.SymFrame.inclE_smul_mem_wLf (w : HeightOneSpectrum (𝓞 D.host.E)) (a : 𝓞 X.B.I.E)
    (ha : ∃ b ∈ w.asIdeal, X.ιE (a : X.B.I.E) = (b : D.host.E)) {y : VA X.B.I} (hy : y ∈ X.B.I.Lf) :
    Formalism.UG.inclE (F := X.B.I.F) (Formalism.MainNotions.S.Af X.B.I.F) (a : X.B.I.E) • y ∈ wLf X w := by sorry

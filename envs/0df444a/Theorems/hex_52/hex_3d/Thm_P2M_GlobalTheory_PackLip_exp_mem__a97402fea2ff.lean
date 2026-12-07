-- Prove2me | Theorems.hex_52.hex_3d.Thm_P2M_GlobalTheory_PackLip_exp_mem__a97402fea2ff
-- name    : P2M_GlobalTheory_PackLip_exp_mem__a97402fea2ff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:28:36.155453+00:00
-- url     : https://prove2.me/theorems/523d66f1-c760-5bad-8de6-a0efba6db5b0
-- title:
--   P2 M Global Theory Pack Lip exp mem  a97402fea2ff: P2 M Global Theory Pack Lip exp mem  a97402fea2ff
-- statement:
--   The P2 M Global Theory Pack Lip exp mem  a97402fea2ff construction uses the P2 M Global Theory Pack Lip exp mem  a97402fea2ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SmoothVectorMatrixCoeffIntegrable.lean#L94-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SmoothVectorMatrixCoeffIntegrable.lean#L94-L99

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_16.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_Adapted
import Definitions.hex_67.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameter
import Definitions.hex_c2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbLEqEmbOptL
import Definitions.hex_99.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryStabiliserEmbeddingNormLaws
import Definitions.hex_31.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DKerHasCompactSupport
import Definitions.hex_9e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothVectorMatrixCoeffIntegrable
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
noncomputable section
open GlobalTheory GlobalTheory.PackLip
open Formalism.MainNotions.S GlobalTheory.Ell
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem P2M_GlobalTheory_PackLip_exp_mem__a97402fea2ff {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y ∈ lieOf (Formalism.REAL.Jm ε)) (t : ℝ) :
    NormedSpace.exp (t • Y) ∈ UJset ε := by sorry

alias «GlobalTheory».«PackLip».«exp_mem'» := P2M_GlobalTheory_PackLip_exp_mem__a97402fea2ff

-- Prove2me | Theorems.hex_ac.hex_ac.Thm_GlobalTheory_ClassSumSpan_raw_at_point
-- name    : GlobalTheory.ClassSumSpan.raw_at_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:12:31.468019+00:00
-- url     : https://prove2.me/theorems/acace19f-a015-5cc5-ae20-74908c7420e4
-- title:
--   Class Sum Span: raw at point
-- statement:
--   The Class Sum Span construction uses the raw at point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassSumsSpan.lean#L60-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassSumsSpan.lean#L60-L72

import Mathlib
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_fd.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolSub0LeSpanRaw
import Definitions.hex_a7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RawSeriesMoveDatum
import Definitions.hex_79.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFrameDeltaChange
import Definitions.hex_c5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesThird
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfFiniteIndex
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicLinearIndependent
import Definitions.hex_b2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOmegaField
import Definitions.hex_9f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHomogeneousOfRowDeg
import Definitions.hex_4e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesFirstStatement
import Definitions.hex_04.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelExtensionSecondStatement
import Definitions.hex_c8.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesSixthStatement
import Definitions.hex_bf.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelUnitValues
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalUnitaryMoveSelfDualToSplitStatement
import Definitions.hex_f7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelTensorValues
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumsSpan
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField Matrix IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ClassSumSpan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Geo.Tor.Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.ClassSumSpan.raw_at_point [StarRing (𝓞 E)] (nab : NabV Xo c) (hnab : IsNab Xo c nab) {n : ℕ} {Λ : GenLat E n} {N : ℕ}
    (hU : Λ.Unimod) (hT : Λ.TrivAt l.M) (hO : Λ.LevOK N l.M) {a : (E →+* ℂ) × ℕ → ℕ} {P : MvPolynomial (LtN Dw n) c.F}
    (hP : P ∈ harmL c Λ a) (w : (Fin n → LevQ Dw l) → c.F) {f : Rul Xo c} (hf : f ∈ sec Xo c a n)
    (h : ∀ (p : TRing c.F) (y : FrPt Xo c p.R), thLaValAt Xo c nab w Λ N P y (f p y))
    (S : Type) [Field S] [Algebra c.F S] (y : FrPt Xo c S) : ShortValAt Xo c nab w Λ 1 N P y (evR Xo c f y) := by sorry

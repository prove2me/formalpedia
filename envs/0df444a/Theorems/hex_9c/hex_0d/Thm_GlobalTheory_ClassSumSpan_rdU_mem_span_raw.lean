-- Prove2me | Theorems.hex_9c.hex_0d.Thm_GlobalTheory_ClassSumSpan_rdU_mem_span_raw
-- name    : GlobalTheory.ClassSumSpan.rdU_mem_span_raw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:12:33.887564+00:00
-- url     : https://prove2.me/theorems/9c0df2a5-b45c-50dd-92ad-7f9041f225ea
-- title:
--   Class Sum Span: rd U mem span raw
-- statement:
--   The Class Sum Span construction uses the rd U mem span raw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassSumsSpan.lean#L199-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassSumsSpan.lean#L199-L235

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
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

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
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {i : Fin D.R.m} {Tp : Type} {tup : Tp → T0}
set_option maxHeartbeats 1000000

theorem GlobalTheory.ClassSumSpan.rdU_mem_span_raw (hT : LawsJ T) (O : OMDat T.toCore R i Tp tup) (κ : WeightFamilies.Wt D ((i : ℕ) + 1))
    (hn : κ.n = (Vc D i).rank) (hsz : 8 * D.R.f * D.R.r + 4 ≤ (Vc D i).rank) [StarRing (𝓞 D.host.E)]
    (nab : NabV (T.Q.Xo ((i : ℕ) + 1)) O.c') (hnab : IsNab _ O.c' nab) {bad : ℕ} (hb : 0 < bad)
    (x1 : Fin (Vc D i).rank → LevQc (T.Q.Dw ((i : ℕ) + 1)) T.Q.l) (hx : Submodule.span (𝓞 D.host.E) (Set.range x1) = ⊤)
    {f : Rul (T.Q.Xo ((i : ℕ) + 1)) O.c'} (hf : f ∈ GlobalTheory.OneMapAll.cuspOver O κ) :
    rdU (unfO O) f ∈ Submodule.span ℂ (rdU (unfO O) '' {f | f ∈ sec _ O.c' (wtA κ) (Vc D i).rank ∧
      ∃ (La : GenLat D.host.E (Vc D i).rank) (N : ℕ) (P : MvPolynomial (LtN (T.Q.Dw ((i : ℕ) + 1)) (Vc D i).rank) O.c'.F),
        La.Unimod ∧ La.TrivAt bad ∧ La.TrivAt T.Q.l.M ∧ La.LevOK N T.Q.l.M ∧ P ∈ harmL O.c' La (wtA κ) ∧
        ∀ (p : TRing O.c'.F) (y : FrPt _ O.c' p.R), thLaValAt _ O.c' nab (phiHat O.c' (indPhi O.c' x1)) La N P y (f p y)}) := by sorry

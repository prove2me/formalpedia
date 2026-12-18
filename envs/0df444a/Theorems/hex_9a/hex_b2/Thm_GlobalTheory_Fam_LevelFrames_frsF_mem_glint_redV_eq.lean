-- Prove2me | Theorems.hex_9a.hex_b2.Thm_GlobalTheory_Fam_LevelFrames_frsF_mem_glint_redV_eq
-- name    : GlobalTheory.Fam.LevelFrames.frsF_mem_glint_redV_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T23:48:03.149775+00:00
-- url     : https://prove2.me/theorems/9ab223ed-8753-51b4-9554-e3d633bc86bd
-- title:
--   Level Frames: frs F mem glint red V eq
-- statement:
--   The Level Frames construction uses the frs F mem glint red V eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueGeometryFiniteFamily.lean#L46-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueGeometryFiniteFamily.lean#L46-L64

import Mathlib
import Definitions.hex_24.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PenXiIsLocFac
import Definitions.hex_17.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocXiEqMulMidXi
import Definitions.hex_10.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_XiStd
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_d7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowCharacterIdAddQSmulLatticePreservingEqOne
import Definitions.hex_30.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupModTypePrime
import Definitions.hex_d7.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_XiStdEqConstMulLocXi
import Definitions.hex_b3.hex_c7.Def_Formalism_LocalToGlobal_Columns_DiagUnitMemAndNormalizesKOne
import Definitions.hex_e0.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryFiniteFamily
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_93.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_p0
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.QPl GlobalTheory.QTw GlobalTheory.AdForm GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Fam
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SymBridge GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain ValuativeRel
open GlobalTheory GlobalTheory.Fam GlobalTheory.Fam.LevelFrames
set_option maxHeartbeats 1000000

theorem GlobalTheory.Fam.LevelFrames.frsF_mem_glint_redV_eq : ∀ {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} {I : TC B X} {l : I.Laws} {Z : TC.Later B (I.cols l)} {L : SizeData₂ (I.rec7 l Z)} {hT : GatTies (I.rec7 l Z)} {Gi : Formalism.MainNotions.G.Inst (I.rec7 l Z) L} {Gl : Formalism.MainNotions.G.LatInst (I.rec7 l Z)} {Kc : Formalism.MainNotions.G.Consts} {Yd : DivX (I.rec7 l Z)} {cX : ExtraC} {ex : Extra (I.rec7 l Z) L hT Gi Gl Kc Yd cX} (W : RealPack ex), AllTrue W → ∀ (u : B.Word) (a : GeoAll W u), a.Is → a.True → ∀ (n : Fin a.n) (t : W.P.T) (J : QJ a t), J.Reads → ∀ (j : ℕ), j + 1 ≤ B.R.m → ∀ (β : J.Ch₀ j) (P : GlobalTheory.QTw.BadPr I (W.P.I.tup t)), P.1 = (a.pl n).1 →
    Formalism.L2.Col.frsF I.sel (I.tup (W.P.I.tup t)) (J.A.p0 j β).1.1 P ∈ Formalism.L2.Col.GLint B.fields.E (B.R.N j) P.1 ∧
    ∀ x ∈ Formalism.L2.Col.stdAt B.fields.E (B.R.N j) P.1, Formalism.L2.Col.redV P.1 (Formalism.L2.Col.frsF I.sel (I.tup (W.P.I.tup t)) (J.A.p0 j β).1.1 P x) = Formalism.L2.Col.redV P.1 x := by sorry

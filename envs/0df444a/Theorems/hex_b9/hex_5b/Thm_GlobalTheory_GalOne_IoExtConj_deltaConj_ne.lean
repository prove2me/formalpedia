-- Prove2me | Theorems.hex_b9.hex_5b.Thm_GlobalTheory_GalOne_IoExtConj_deltaConj_ne
-- name    : GlobalTheory.GalOne.IoExtConj.deltaConj_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:34:13.655493+00:00
-- url     : https://prove2.me/theorems/b95b609b-a1e8-553e-b161-265ae5ad3455
-- title:
--   Io Ext Conj: delta Conj ne
-- statement:
--   The Io Ext Conj construction uses the delta Conj ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateWeilRepresentationFifth.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateWeilRepresentationFifth.lean#L26-L32

import Mathlib
import Definitions.hex_d0.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrAtEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_82.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionOfLowSmoothLines
import Definitions.hex_75.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolShapeOfOverK
import Definitions.hex_ae.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalVectorsHolomorphicModelUniqueUpToPhaseStatement
import Definitions.hex_45.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingConjugateOscillatorFirst
import Definitions.hex_5d.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFockVacuumProperties
import Definitions.hex_f3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientConjugateThetaForm
import Definitions.hex_df.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateWeilRepresentationFifth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature GlobalTheory.GalLift GlobalTheory.GalOne
open GlobalTheory GlobalTheory.GalOne GlobalTheory.GalOne.IoExtConj
open GlobalTheory.AdTh.IoExtPf
open scoped Classical

theorem GlobalTheory.GalOne.IoExtConj.deltaConj_ne {D : D7} (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) : deltaConj (D := D) i σ ≠ 0 := by sorry

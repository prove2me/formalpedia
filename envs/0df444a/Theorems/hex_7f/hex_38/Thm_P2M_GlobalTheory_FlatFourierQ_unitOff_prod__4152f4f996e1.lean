-- Prove2me | Theorems.hex_7f.hex_38.Thm_P2M_GlobalTheory_FlatFourierQ_unitOff_prod__4152f4f996e1
-- name    : P2M_GlobalTheory_FlatFourierQ_unitOff_prod__4152f4f996e1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:30:09.732332+00:00
-- url     : https://prove2.me/theorems/7f38ef49-8e66-5b93-bc8f-db91548ca0eb
-- title:
--   P2 M Global Theory Flat Fourier Q unit Off prod  4152f4f996e1: P2 M Global Theory Flat Fourier Q unit Off prod  4152f4f996e1
-- statement:
--   The P2 M Global Theory Flat Fourier Q unit Off prod  4152f4f996e1 construction uses the P2 M Global Theory Flat Fourier Q unit Off prod  4152f4f996e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidueTwistFactorEqUnitMulFlatFourier.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidueTwistFactorEqUnitMulFlatFourier.lean#L26-L33

import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FourierFlatCharacterDatumFiniteFieldStatement
import Definitions.hex_57.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidueTwistFactorEqUnitMulFlatFourier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ConjTwist GlobalTheory.GalTw ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.FlatFourierQ

theorem P2M_GlobalTheory_FlatFourierQ_unitOff_prod__4152f4f996e1 {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, UnitOff N (f i)) :
    UnitOff N (∏ i ∈ s, f i) := by sorry

alias «GlobalTheory».«FlatFourierQ».«unitOff_prod'» := P2M_GlobalTheory_FlatFourierQ_unitOff_prod__4152f4f996e1

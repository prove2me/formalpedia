-- Prove2me | Theorems.hex_ab.hex_41.Thm_P2M_GlobalTheory_FlatFourierQ_dite_prod__9cd9e728fdcb
-- name    : P2M_GlobalTheory_FlatFourierQ_dite_prod__9cd9e728fdcb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:17:04.406829+00:00
-- url     : https://prove2.me/theorems/ab416f66-6e0c-5dfc-a8d3-94bc56c7ff69
-- title:
--   P2 M Global Theory Flat Fourier Q dite prod  9cd9e728fdcb: P2 M Global Theory Flat Fourier Q dite prod  9cd9e728fdcb
-- statement:
--   The P2 M Global Theory Flat Fourier Q dite prod  9cd9e728fdcb construction uses the P2 M Global Theory Flat Fourier Q dite prod  9cd9e728fdcb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidueTwistFactorEqUnitMulFlatFourier.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidueTwistFactorEqUnitMulFlatFourier.lean#L44-L51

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

theorem P2M_GlobalTheory_FlatFourierQ_dite_prod__9cd9e728fdcb {ι : Type} (Q : Finset ι) (p : ι → Prop) (f : ∀ i, p i → ℂ) :
    (if h : ∀ i ∈ Q, p i then ∏ i ∈ Q.attach, f i.1 (h i.1 i.2) else 0) =
      ∏ i ∈ Q.attach, if h : p i.1 then f i.1 h else 0 := by sorry

alias «GlobalTheory».«FlatFourierQ».«dite_prod'» := P2M_GlobalTheory_FlatFourierQ_dite_prod__9cd9e728fdcb

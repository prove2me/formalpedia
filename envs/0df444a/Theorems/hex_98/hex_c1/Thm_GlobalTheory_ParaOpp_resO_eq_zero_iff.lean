-- Prove2me | Theorems.hex_98.hex_c1.Thm_GlobalTheory_ParaOpp_resO_eq_zero_iff
-- name    : GlobalTheory.ParaOpp.resO_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T09:58:59.697741+00:00
-- url     : https://prove2.me/theorems/98c1fcbc-d7f3-5f9b-984d-8af655a968bb
-- title:
--   Para Opp: res O eq zero iff
-- statement:
--   The Para Opp construction uses the res O eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceEqOfAutomorphismMapsParahoric.lean#L107-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceEqOfAutomorphismMapsParahoric.lean#L107-L111

import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsHecke
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitPlaceParahoricSubgroupCharacter
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_3e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceEqOfAutomorphismMapsParahoric
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open Formalism.AUTREP (GAf)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory.LevCmp
open GlobalTheory.TwistChoice (Reading ReadsAt)
noncomputable section
open GlobalTheory GlobalTheory.ParaOpp
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L

theorem GlobalTheory.ParaOpp.resO_eq_zero_iff {w : HeightOneSpectrum (𝓞 L⁺)} (x : (w.adicCompletionIntegers L⁺).toSubring) :
    resO w x = 0 ↔ Valued.v (x : w.adicCompletion L⁺) < 1 := by sorry

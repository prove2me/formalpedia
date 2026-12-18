-- Prove2me | Theorems.hex_ad.hex_a6.Thm_GlobalTheory_ElemAtStates_allSt_mono
-- name    : GlobalTheory.ElemAtStates.allSt_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T09:33:47.575717+00:00
-- url     : https://prove2.me/theorems/ada694e2-24e8-51be-ab39-9588e73c4c6a
-- title:
--   Elem At States: all St mono
-- statement:
--   The Elem At States construction uses the all St mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RayPrimeHostIntegral.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RayPrimeHostIntegral.lean#L22-L24

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_58.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarMemIntegralLatticeStatement
import Definitions.hex_25.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentIntegralValuedStatement
import Definitions.hex_e3.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AuxiliaryPlacesSplitStatement
import Definitions.hex_f7.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationFixedLatticeStatement
import Definitions.hex_ce.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingOfIntegersEmbeddingFixedStatement
import Definitions.hex_2b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormElementCongruenceStatement
import Definitions.hex_da.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRayPrimeOfNormIntegerCongruentOneStatement
import Definitions.hex_9a.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayPrimeHostIntegral
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open GlobalTheory GlobalTheory.ElemAtStates

theorem GlobalTheory.ElemAtStates.allSt_mono {p q : ∀ (K : Ctx) (B : Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (P : Pre2 K w), St P → Prop}
    (h : AllSt p) (hq : ∀ K B f T w P x, p K B f T w P x → q K B f T w P x) : AllSt q := by sorry

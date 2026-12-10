-- Prove2me | Theorems.hex_95.hex_62.Thm_GlobalTheory_FrameProdLoc_mem_locGrp_of_isLocEnv
-- name    : GlobalTheory.FrameProdLoc.mem_locGrp_of_isLocEnv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T11:29:50.324481+00:00
-- url     : https://prove2.me/theorems/9562a27f-dfdd-5bc6-93c9-9141d72ff45c
-- title:
--   Frame Prod Loc: mem loc Grp of is Loc Env
-- statement:
--   The Frame Prod Loc construction uses the mem loc Grp of is Loc Env property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocalAtPlaceConjProduct.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocalAtPlaceConjProduct.lean#L13-L17

import Mathlib
import Definitions.hex_d5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassesAt
import Definitions.hex_f1.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceSupportLevelStandardCoordinates
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_4e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPrimeIdemOfInert
import Definitions.hex_d2.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalAtPlaceConjProduct
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_a9.hex_18.Thm_Formalism_MainNotions_S_TieN_JtOrbOKN_ok

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.FrameOf
open scoped TensorProduct
open Formalism.IndefR.Mult Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameProdLoc

theorem GlobalTheory.FrameProdLoc.mem_locGrp_of_isLocEnv {D : D7} (V : Formalism.BasicNotions.TH.HSp D) {Pl0 : Type} (pl : Pl0 → Pl D.host.E) (ok : Set Pl0)
    (i : ok × ℕ) (x : Bridge.Gf V) (h : isLocEnv V pl ok i x) :
    x ∈ GlobalTheory.HeckeRowsCompare.locGrp V ((pl i.1).under (𝓞 D.host.F)) := by sorry

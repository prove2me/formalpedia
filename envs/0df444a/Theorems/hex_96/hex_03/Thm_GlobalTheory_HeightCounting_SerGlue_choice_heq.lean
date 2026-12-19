-- Prove2me | Theorems.hex_96.hex_03.Thm_GlobalTheory_HeightCounting_SerGlue_choice_heq
-- name    : GlobalTheory.HeightCounting.SerGlue.choice_heq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T07:39:49.42428+00:00
-- url     : https://prove2.me/theorems/9603bd34-f18d-5da8-8526-b241de091ca3
-- title:
--   Ser Glue: choice heq
-- statement:
--   The Ser Glue construction uses the choice heq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMove.lean#L29-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMove.lean#L29-L42

import Mathlib
import Definitions.hex_32.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RealMoveOfParts
import Definitions.hex_1f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DofOTw
import Definitions.hex_41.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingSpecNormalisedCharacterEq
import Definitions.hex_0d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChoiceOfLocalAdmissible
import Definitions.hex_2c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeoExtN
import Definitions.hex_0c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealMoveOfLink
import Definitions.hex_e5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMove
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.TwistChoice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
open GlobalTheory.HeightCounting.SerMove GlobalTheory.HeightCounting.SideCopy GlobalTheory.Mem.R3.Tr
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.SerGlue

theorem GlobalTheory.HeightCounting.SerGlue.choice_heq {A A' : Pre} (h : A' = A)
    {p : HeightOneSpectrum (𝓞 (maximalRealSubfield A.host.E)) → HeightOneSpectrum (𝓞 A.host.E)}
    {p' : HeightOneSpectrum (𝓞 (maximalRealSubfield A'.host.E)) → HeightOneSpectrum (𝓞 A'.host.E)}
    (hp : ∀ v, NG.OverPl (p v) v) (hp' : ∀ v, NG.OverPl (p' v) v)
    {s : HeightOneSpectrum (𝓞 A.host.F) → HeightOneSpectrum (𝓞 A.host.E)}
    {s' : HeightOneSpectrum (𝓞 A'.host.F) → HeightOneSpectrum (𝓞 A'.host.E)} (hs : HEq s' s)
    (r : Set.range p = Set.range s) (r' : Set.range p' = Set.range s') : HEq p p' := by sorry

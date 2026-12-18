-- Prove2me | Theorems.hex_6f.hex_0a.Thm_P2M_GlobalTheory_CompAtUniq_ball_mem_nhds__13f3ed4e9ba3
-- name    : P2M_GlobalTheory_CompAtUniq_ball_mem_nhds__13f3ed4e9ba3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T10:43:34.15694+00:00
-- url     : https://prove2.me/theorems/6f0a2257-b623-50b1-8589-d3637c0ce3d6
-- title:
--   P2 M Global Theory Comp At Uniq ball mem nhds  13f3ed4e9ba3: P2 M Global Theory Comp At Uniq ball mem nhds  13f3ed4e9ba3
-- statement:
--   The P2 M Global Theory Comp At Uniq ball mem nhds  13f3ed4e9ba3 construction uses the P2 M Global Theory Comp At Uniq ball mem nhds  13f3ed4e9ba3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeCharacterSplitPlaceComponentUnique.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeCharacterSplitPlaceComponentUnique.lean#L19-L23

import Mathlib
import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsHecke
import Definitions.hex_d7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterSplitPlaceComponentUnique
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
open GlobalTheory GlobalTheory.CompAtUniq
open Topology
open scoped WithZero

theorem P2M_GlobalTheory_CompAtUniq_ball_mem_nhds__13f3ed4e9ba3 {K : Type} [Field K] [Valued K ℤᵐ⁰] (x r : K) (hr : r ≠ 0) :
    {y | Valued.v (y - x) < Valued.v r} ∈ 𝓝 x := by sorry

alias «GlobalTheory».«CompAtUniq».«ball_mem_nhds'» := P2M_GlobalTheory_CompAtUniq_ball_mem_nhds__13f3ed4e9ba3

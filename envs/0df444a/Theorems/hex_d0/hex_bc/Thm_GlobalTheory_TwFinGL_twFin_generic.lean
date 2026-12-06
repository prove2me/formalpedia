-- Prove2me | Theorems.hex_d0.hex_bc.Thm_GlobalTheory_TwFinGL_twFin_generic
-- name    : GlobalTheory.TwFinGL.twFin_generic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:39:16.902496+00:00
-- url     : https://prove2.me/theorems/d0bc110f-2850-58fa-b6c4-017a0acac19f
-- title:
--   Tw Fin GL: tw Fin generic
-- statement:
--   The Tw Fin GL construction uses the tw Fin generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedFinitenessSeparableNorm.lean#L17-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedFinitenessSeparableNorm.lean#L17-L52

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_b9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwFin
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigResIterateEqSelf
import Definitions.hex_0d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigKQMemIntKQ
import Definitions.hex_b5.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitarySimilitudeIntegralSubgroupCommensuratedFr
import Definitions.hex_de.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerNormInvariantStatement
import Definitions.hex_7a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFixedCosetDecompositionStatement
import Definitions.hex_73.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormFixedDecompositionStatement
import Definitions.hex_4c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparableCentralizerCommutativeStatement
import Definitions.hex_ce.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerFinitelyGeneratedModOpenStatement
import Definitions.hex_7c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFinitenessSeparableNorm
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.TwFinGL

theorem GlobalTheory.TwFinGL.twFin_generic : ∀ {H : Type} [Group H] (θ : H →* H) (K₀ : Subgroup H) (δ : H) (r : ℕ), 0 < r → (∀ h, (⇑θ)^[r] h = h) →
    (∀ k ∈ K₀, θ k ∈ K₀) → (∀ g : H, Subgroup.Commensurable (K₀.map (MulAut.conj g).toMonoidHom) K₀) →
    (∀ a ∈ Subgroup.centralizer {GlobalTheory.LKMid.nrmG θ r δ}, ∀ b ∈ Subgroup.centralizer {GlobalTheory.LKMid.nrmG θ r δ}, a * b = b * a) →
    (∃ G : Finset H, (∀ g ∈ G, g ∈ Subgroup.centralizer {GlobalTheory.LKMid.nrmG θ r δ}) ∧
      Subgroup.centralizer {GlobalTheory.LKMid.nrmG θ r δ} ≤
        Subgroup.closure ((G : Set H) ∪ ((Subgroup.centralizer {GlobalTheory.LKMid.nrmG θ r δ} ⊓ K₀ : Subgroup H) : Set H))) →
    GlobalTheory.TwFin.TwFin θ K₀ δ (GlobalTheory.LKMid.nrmG θ r δ) := by sorry

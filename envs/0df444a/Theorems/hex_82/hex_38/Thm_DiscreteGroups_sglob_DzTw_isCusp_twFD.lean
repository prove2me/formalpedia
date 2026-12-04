-- Prove2me | Theorems.hex_82.hex_38.Thm_DiscreteGroups_sglob_DzTw_isCusp_twFD
-- name    : DiscreteGroups.sglob.DzTw.isCusp_twFD
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:28:10.080604+00:00
-- url     : https://prove2.me/theorems/82382792-9933-57df-98ac-16d75292b9de
-- title:
--   Dz Tw: is Cusp tw FD
-- statement:
--   The Dz Tw construction uses the is Cusp tw FD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzTwFin.lean#L73-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzTwFin.lean#L73-L79

import Mathlib
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_4a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrincipalCongruenceFixedVectorsLeSmoothVectors
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_81.hex_63.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTwFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.GLq GlobalTheory.SmGL CategoryTheory
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzTw
variable {g : ℕ} [Fact g.Prime] {n : ℕ}

theorem DiscreteGroups.sglob.DzTw.isCusp_twFD (τ : FDRep ℂ (Gn g n)) (χ₀ : (ZMod g)ˣ →* ℂˣ) (hτ : IsCusp τ.character) :
    IsCusp (twFD τ χ₀).character := by sorry

-- Prove2me | Theorems.hex_d4.hex_97.Thm_P2M_GlobalTheory_HodgeCoh_hom_ext___5d0f23f3336e
-- name    : P2M_GlobalTheory_HodgeCoh_hom_ext___5d0f23f3336e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:08:36.209913+00:00
-- url     : https://prove2.me/theorems/d4979a63-d3a3-5719-b2d1-74730de79cff
-- title:
--   P2 M Global Theory Hodge Coh hom ext   5d0f23f3336e: P2 M Global Theory Hodge Coh hom ext   5d0f23f3336e
-- statement:
--   The P2 M Global Theory Hodge Coh hom ext   5d0f23f3336e construction uses the P2 M Global Theory Hodge Coh hom ext   5d0f23f3336e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L54-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L54-L80

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh GlobalTheory.CechDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh

theorem P2M_GlobalTheory_HodgeCoh_hom_ext___5d0f23f3336e {X : Scheme.{0}} (V : X.Opens) {G : X.Modules} {F : (V : Scheme.{0}).Modules}
    (a b : G ⟶ (Scheme.Modules.pushforward V.ι).obj F)
    (h : ∀ U : X.Opens, IsAffineOpen U → U ≤ V → ∀ x, a.app U x = b.app U x) : a = b := by sorry

alias «GlobalTheory».«HodgeCoh».«hom_ext_ι» := P2M_GlobalTheory_HodgeCoh_hom_ext___5d0f23f3336e

-- Prove2me | Theorems.hex_5e.hex_f1.Thm_GlobalTheory_HodgeCoh_isIso_map_homOfLE
-- name    : GlobalTheory.HodgeCoh.isIso_map_homOfLE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:08:45.770082+00:00
-- url     : https://prove2.me/theorems/5ef1783a-428a-509a-89d9-498af0d69a3b
-- title:
--   Hodge Coh: is Iso map hom Of LE
-- statement:
--   The Hodge Coh construction uses the is Iso map hom Of LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L11-L16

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

theorem GlobalTheory.HodgeCoh.isIso_map_homOfLE {X : Scheme.{0}} {A B : X.Opens} (h : A ≤ B) (e : A = B) :
    IsIso (X.presheaf.map (homOfLE h).op) := by sorry

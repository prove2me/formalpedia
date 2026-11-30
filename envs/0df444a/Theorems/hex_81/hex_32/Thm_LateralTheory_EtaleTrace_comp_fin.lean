-- Prove2me | Theorems.hex_81.hex_32.Thm_LateralTheory_EtaleTrace_comp_fin
-- name    : LateralTheory.EtaleTrace.comp_fin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:27:52.002704+00:00
-- url     : https://prove2.me/theorems/8132708f-c38d-509b-9590-7eaf699125ea
-- title:
--   Etale Trace: comp fin
-- statement:
--   The Etale Trace construction uses the comp fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LCompDecPf.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LCompDecPf.lean#L44-L51

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_6b.hex_ac.Def_Development_EtaleCohomology_EtaleTrace_LCompDecPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleTrace

theorem LateralTheory.EtaleTrace.comp_fin {k : Type} [Field k] (d : ℕ) {X : Scheme.{0}} (p : X ⟶ S k) (hp : SP d p) :
    Finite (_root_.ConnectedComponents X) ∧ ∀ x : X, IsOpen (connectedComponent x) := by sorry

-- Prove2me | Theorems.hex_ce.hex_ef.Thm_LateralTheory_EtaleFoundations_TwLocPf_twGen_res
-- name    : LateralTheory.EtaleFoundations.TwLocPf.twGen_res
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:39:37.11116+00:00
-- url     : https://prove2.me/theorems/ceefc7cf-2ea5-5d4f-af85-2ad7053d6e72
-- title:
--   Tw Loc Pf: tw Gen res
-- statement:
--   The Tw Loc Pf construction uses the tw Gen res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwLocPfR.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwLocPfR.lean#L16-L22

import Definitions.hex_cd.hex_50.Def_Development_EtaleCohomology_TateTwists_StrictHenselianAcyclic
import Definitions.hex_a4.hex_cc.Def_Development_EtaleCohomology_TateTwists_TwLocPfR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct GlobalTheory.EtC GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwLocPf

theorem LateralTheory.EtaleFoundations.TwLocPf.twGen_res (q : ℕ) (i : ℤ) (V U : Scheme.{0}) (g : V ⟶ U) (ζ : Prim q Γ(U, ⊤)) :
    Sec.res g (twGen i ζ) = twGen i (ζ.map g.appTop.hom) := by sorry

-- Prove2me | Theorems.hex_5a.hex_eb.Thm_LateralTheory_EtaleTrace_LSplitPf_Sch_cov
-- name    : LateralTheory.EtaleTrace.LSplitPf.Sch.cov
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:38:13.739174+00:00
-- url     : https://prove2.me/theorems/5aebd31d-f00b-56cc-9e6a-17f7d62a3f16
-- title:
--   Sch: cov
-- statement:
--   The Sch construction uses the cov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LocalSplitting/Cover2.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LocalSplitting/Cover2.lean#L9-L21

import Definitions.hex_a1.hex_92.Def_Development_EtaleCohomology_EtaleTrace_LTwoEpiPf
import Definitions.hex_44.hex_92.Def_Development_EtaleCohomology_EtaleTrace_LDblPf
import Definitions.hex_6c.hex_db.Def_Development_EtaleCohomology_EtaleTrace_LocalSplitting_Cover2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LSplitPf LateralTheory.EtaleTrace.LSplitPf.Sch

theorem LateralTheory.EtaleTrace.LSplitPf.Sch.cov {X : Scheme.{0}} (O1 O2 : X.Opens) (hcov : O1 ⊔ O2 = ⊤) :
    Sieve.ofArrows (fun b : Bool => cond b (O1 : Scheme.{0}) O2) (fun b => match b with | true => O1.ι | false => O2.ι) ∈
      Scheme.etaleTopology.{0} X := by sorry

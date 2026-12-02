-- Prove2me | Theorems.hex_c4.hex_80.Thm_LateralTheory_EtaleTrace_exists_prim
-- name    : LateralTheory.EtaleTrace.exists_prim
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:40:35.138922+00:00
-- url     : https://prove2.me/theorems/c4808e29-eb4f-5a32-a93d-5d13c13bc7fc
-- title:
--   Etale Trace: exists prim
-- statement:
--   The Etale Trace construction uses the exists prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TorsionH0PointOfLocalTwist.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TorsionH0PointOfLocalTwist.lean#L20-L30

import Definitions.hex_a6.hex_f4.Def_Development_EtaleCohomology_EtaleTrace_EtaleTateTwistSectionsDeterminedByPointsOfProper
import Definitions.hex_cd.hex_50.Def_Development_EtaleCohomology_TateTwists_StrictHenselianAcyclic
import Definitions.hex_63.hex_77.Def_Development_EtaleCohomology_EtaleTrace_TorsionH0PointOfLocalTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.EtaleTrace

theorem LateralTheory.EtaleTrace.exists_prim (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [IsAlgClosed k] (hl : (l : k) ≠ 0) (j : ℕ) :
    Nonempty (Prim (l ^ j) Γ(S k, ⊤)) := by sorry

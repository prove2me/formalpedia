-- Prove2me | Theorems.hex_80.hex_22.Thm_LateralTheory_E_LeafCov2Pf_etLoc_of_opens
-- name    : LateralTheory.E.LeafCov2Pf.etLoc_of_opens
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:31:33.235929+00:00
-- url     : https://prove2.me/theorems/80227399-6791-5772-8c19-3c47cd7a1b10
-- title:
--   Leaf Cov2 Pf: et Loc of opens
-- statement:
--   The Leaf Cov2 Pf construction uses the et Loc of opens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtLocOfOpens.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtLocOfOpens.lean#L9-L17

import Definitions.hex_f3.hex_9d.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingPf
import Definitions.hex_d4.hex_bb.Def_Development_EtaleCohomology_EtaleSheaves_EtLocOfOpens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafCov2Pf
open LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcRingPf

theorem LateralTheory.E.LeafCov2Pf.etLoc_of_opens (T : Scheme.{0}) (P : ∀ V : Scheme.{0}, (V ⟶ T) → Prop)
    (hP : ∀ {V V' : Scheme.{0}} (j : V' ⟶ V) (k : V ⟶ T), P V k → P V' (j ≫ k))
    {s : Type} (O : s → T.Opens) (hO : TopologicalSpace.IsOpenCover O) (hι : ∀ i, P _ (O i).ι) :
    EtLoc T P := by sorry

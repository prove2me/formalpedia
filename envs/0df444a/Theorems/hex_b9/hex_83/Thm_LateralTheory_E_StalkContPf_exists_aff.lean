-- Prove2me | Theorems.hex_b9.hex_83.Thm_LateralTheory_E_StalkContPf_exists_aff
-- name    : LateralTheory.E.StalkContPf.exists_aff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:58:56.236585+00:00
-- url     : https://prove2.me/theorems/b983b8f1-89db-59b5-80bc-0764fde53816
-- title:
--   Stalk Cont Pf: exists aff
-- statement:
--   The Stalk Cont Pf construction uses the exists aff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StalkContPf.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StalkContPf.lean#L31-L33

import Definitions.hex_df.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_StalkGermPf
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_cb.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_StalkContPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf LateralTheory.E.StalkGermPf GlobalTheory.StalkLimit
open LateralTheory LateralTheory.E LateralTheory.E.StalkContPf
set_option backward.isDefEq.respectTransparency false
variable {X S : Scheme.{0}}

theorem LateralTheory.E.StalkContPf.exists_aff (s : S) (U : S.Opens) (hs : s ∈ U) : ∃ V : AffNhd s, V.1 ≤ U := by sorry
